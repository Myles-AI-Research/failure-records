"""Reproduce the date experiment. Standard library only."""

import argparse
import csv
import io
import json
from collections import defaultdict
from math import sqrt
from pathlib import Path
from random import Random
from statistics import fmean, stdev

from archive import (
    BOUNDED, EXACT, Plan, bits, decode, direct_encoding, encode, layout, read_direct
)
from dates import (
    M, POPULATIONS, SLOTS, binary_skills, execute, fields, fresh_skill, history,
    observe, reversal, scores4, world
)


BUDGETS = (12, 24, 36, 48)
METHODS = (("success", 0), ("margins", 0), ("direct", 0)) + tuple(
    (m, 0) for m in EXACT) + tuple((m, b) for b in BUDGETS for m in BOUNDED)
SIZES = (64, 512)
ROOT = Path(__file__).resolve().parent


def save(t, x, mode, b, rng):
    if mode == "direct":
        return direct_encoding(t, x)
    if mode == "success":
        h = bits(t.n + 1)
        return (t.s[0] + (t.s[1] << h)).to_bytes((2*h + 7)//8, "little")
    return encode(t, x, mode, b, rng)


def load(blob, n, mode, b):
    if mode == "direct":
        (a, b), x, y = read_direct(blob, n, M)
        return Plan(4*(a-b), tuple(i-j for i, j in zip(x, y)))
    if mode == "success":
        b, a = divmod(int.from_bytes(blob, "little"), 1 << bits(n+1))
        return Plan(4*(a-b), (0,) * M)
    return decode(blob, n, M, mode, b)


def measure(rows, weights, panel, skills, slots):
    """Generate both potential outcomes. No codec can see these measurements."""
    out = []
    for q in skills:
        historical = scores4(rows, q)
        full = int(historical[0] < historical[1])
        results = [execute(p, q, slots) for p in panel]
        hits, retries = zip(*results)
        if tuple(4*h//len(slots) for h in hits) != scores4(weights, q):
            raise AssertionError("parser outcomes disagree with population")
        out.append((q, historical, full, hits, retries))
    return out


def trial(mode, b, blob, n, census, fractional):
    policy = load(blob, n, mode, b)
    emp = worst = mistakes = hits = retries = wins = losses = 0
    maximizer = -1
    for i, (q, past, full, success, calls) in enumerate(census):
        action = policy.choose(q)
        loss = past[full] - past[action]
        emp += loss
        if loss > worst:
            worst, maximizer = loss, i
        mistakes += loss > 0
        hits += success[action]
        retries += calls[action]
        wins += success[action] > success[full]
        losses += success[action] < success[full]
    q, past, full, success, calls = fractional
    action = policy.choose(q)
    single = past[full] - past[action]
    if mode in EXACT + ("direct",) and (emp or single or wins or losses or action != full):
        raise AssertionError("lossless method differs from full replay")
    return dict(mode=mode, B=b, blob=blob.hex(), bytes=len(blob),
                emp4=emp, worst4=worst, witness=maximizer, wrong=mistakes,
                hits=hits, retries=retries, better=wins, worse=losses,
                draw_action=action, draw_emp4=single, draw_hits=success[action],
                draw_retries=calls[action])


def history_run(name, seed, n):
    weights = world(name, seed)
    (t, x), rows = observe(history(name, seed, weights, n))
    # This is the ONLY archive-writing step. No skills have been drawn.
    frames = {(m, b): save(t, x, m, b, Random(f"archive/{name}/{seed}/{n}/{b}"))
              for m, b in METHODS}
    panel = tuple(fields(w) for w in weights)
    binary = binary_skills()
    draw = fresh_skill(name, seed)
    census = measure(rows, weights, panel, binary, (0,))
    fractional, = measure(rows, weights, panel, (draw,), range(4))
    payloads = {m: layout(t, m, 0)[1] for m in EXACT}
    meta = dict(population=name, seed=seed, n=n, weights=weights, rows=rows,
                draw=draw, public_bits=t.side_bits, direct_bits=t.direct_bits,
                payloads=payloads,
                oracle=sum(max(hits) for _, _, _, hits, _ in census),
                full=sum(hits[a] for _, _, a, hits, _ in census),
                draw_oracle=max(fractional[3]), draw_full=fractional[3][fractional[2]])
    records = []
    for (mode, b), blob in frames.items():
        results = trial(mode, b, blob, n, census, fractional)
        if mode == "success":
            width = 2 * bits(n+1)
        elif mode == "direct":
            width = t.direct_bits
        else:
            width = t.side_bits + payloads.get(mode, b)
        if len(blob) != (width+7)//8:
            raise AssertionError("unexpected byte count")
        if mode in BOUNDED and payloads["rank"] <= b:
            if blob != save(t, x, "rank", 0, None).ljust(len(blob), b"\0"):
                raise AssertionError("exact fit was missed")
        records.append(dict(population=name, seed=seed, n=n, frame_bits=width, **results))
    return meta, records


def summarize(groups):
    count = len(binary_skills())
    for (name, n, mode, budget), group in groups.items():
        row = dict(population=name, n=n, mode=mode, B=budget, histories=len(group))

        def add(key, values, scale=1, se=False):
            values = [v*scale for v in values]
            row[key] = fmean(values)
            if se:
                row[key+"_se"] = stdev(values) / sqrt(len(values)) if len(values) > 1 else 0

        add("public_bits", (m["public_bits"] for m, _ in group))
        add("frame_bits", (r["frame_bits"] for _, r in group))
        add("bytes", (r["bytes"] for _, r in group))
        if mode in BOUNDED:
            row["rank_fits"] = sum(m["payloads"]["rank"] <= budget for m, _ in group)
        else:
            row["rank_fits"] = ""
        add("emp_pp", (r["emp4"] for _, r in group), 100/(4*n*count), True)
        add("mean_worst_pp", (r["worst4"] for _, r in group), 100/(4*n))
        row["max_pp"] = max(r["worst4"] for _, r in group)*100/(4*n)
        row["error_free"] = sum(r["worst4"] == 0 for _, r in group)
        for key in ("wrong", "better", "worse"):
            row[key] = sum(r[key] for _, r in group)
        for prefix, scale in (("", 100/(SLOTS*count)), ("draw_", 100/(4*SLOTS))):
            add(prefix+"success_pct", (r[prefix+"hits"] for _, r in group), scale, True)
            add(prefix+"retry_pct", (r[prefix+"retries"] for _, r in group), scale)
            add(prefix+"oracle_pct", (m[prefix+"oracle"] for m, _ in group), scale)
            add(prefix+"sampling_pp",
                (m[prefix+"oracle"]-m[prefix+"full"] for m, _ in group), scale, True)
            add(prefix+"gain_pp", (r[prefix+"hits"]-m[prefix+"full"] for m, r in group),
                scale, True)
        add("draw_emp_pp", (r["draw_emp4"] for _, r in group), 100/(4*n), True)
        yield {k: (f"{v:.6f}" if isinstance(v, float) else v) for k, v in row.items()}


def as_csv(records):
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=list(records[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(records)
    return buf.getvalue()


def run(smoke=False):
    groups = defaultdict(list)
    histories, records = [], []
    for name in POPULATIONS:
        for n in SIZES:
            for seed in ((7,) if smoke else range(100, 132)):
                meta, batch = history_run(name, seed, n)
                histories.append(meta)
                records.extend(batch)
                for r in batch:
                    groups[name, n, r["mode"], r["B"]].append((meta, r))
    summaries = list(summarize(groups))
    if len(binary_skills()) != 299:
        raise AssertionError("wrong census size")
    print(f"{len(histories)} histories, {len(records)} frames, {len(summaries)} groups")
    return {
        "histories.json": json.dumps(dict(histories=histories, reversal=reversal()),
                                     separators=(",", ":")) + "\n",
        "trials.csv": as_csv(records),
        "summary.csv": as_csv(summaries),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--smoke", action="store_true", help="development seeds, in memory only")
    mode.add_argument("--write", action="store_true", help="write the evidence beside this script")
    args = parser.parse_args()
    files = run(args.smoke)
    for name, data in files.items():
        if args.write:
            (ROOT/name).write_text(data, encoding="utf-8", newline="\n")
        elif not args.smoke and (ROOT/name).read_text(encoding="utf-8") != data:
            raise SystemExit(f"record mismatch in {name}")
    print("Smoke checks passed." if args.smoke else
          "Saved three result files." if args.write else "Reproduced all three result files.")
