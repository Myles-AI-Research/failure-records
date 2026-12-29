"""One-process component timings on a fixed development workload."""

import argparse
import csv
import platform
import sys
from datetime import date
from random import Random
from statistics import median
from time import perf_counter_ns

from archive import BOUNDED, EXACT, Plan, bits, pack, unpack
from dates import (M, SLOTS, binary_skills, execute, fields, history, observe,
                   scores4, world)
from gaps import compact, gap_plan, padded, read_compact, read_padded
from run import ROOT, load, save


N, B, NAME, SEED = 512, 24, "shared", 5
MODES = ("success", "margins", "plain", "direct", "padded", "compact") + EXACT + BOUNDED


def old_only(log):
    """Allow the old success-only baseline to skip extracting failure states."""
    s = [0, 0]
    for a, records in enumerate(log):
        for wire, expected in records:
            try:
                s[a] += date.fromisoformat(wire) == expected
            except ValueError:
                pass
    return s


def cost(mode, log, panel, queries, seed):
    base = 1 << bits(N+1)
    t0 = perf_counter_ns()
    if mode == "success":
        s = old_only(log)
    else:
        (t, x), rows = observe(log)
    t1 = perf_counter_ns()
    if mode == "success":
        frame = (s[0]+base*s[1]).to_bytes((2*bits(base)+7)//8, "little")
    elif mode == "plain":
        # Store 2m fixed-width counters. Recover both successes from N.
        code = pack(rows[0][1:] + rows[1][1:], (base,)*(2*M))
        frame = code.to_bytes((bits(base)*2*M+7)//8, "little")
    elif mode in ("padded", "compact"):
        diff = tuple(2*a-c for a, c in zip(x, t.c))
        frame = padded(diff, N) if mode == "padded" else compact(diff, N)
    else:
        rng = Random(seed) if mode == "sample" else None
        frame = save(t, x, mode, B, rng)
    t2 = perf_counter_ns()
    if mode == "success":
        b, a = divmod(int.from_bytes(frame, "little"), base)
        choice = int(b > a)
    elif mode == "plain":
        codes = unpack(int.from_bytes(frame, "little"), (base,)*(2*M))
        diff = tuple(a-b for a, b in zip(codes[:M], codes[M:]))
        policy = Plan(-4*sum(diff), diff)
    elif mode in ("padded", "compact"):
        decoder = read_padded if mode == "padded" else read_compact
        policy = gap_plan(decoder(frame, N, M))
    else:
        policy = load(frame, N, mode, B)
    t3 = perf_counter_ns()
    if mode == "success":
        choices = [choice] * len(queries)
    else:
        choices = [policy.choose(q) for q in queries]
    t4 = perf_counter_ns()
    hits = retries = 0
    for a, query in zip(choices, queries):
        ok, attempted = execute(panel[a], query)
        hits += ok
        retries += attempted
    t5 = perf_counter_ns()
    if mode in EXACT + ("direct", "plain", "padded", "compact"):
        if any(scores4(rows, q)[a] < max(scores4(rows, q))
               for a, q in zip(choices, queries)):
            raise AssertionError("lossless benchmark selected the wrong source")
    return dict(mode=mode, frame_bytes=len(frame), deployment=len(queries)*SLOTS,
                hits=hits, retries=retries, read_ns=t1-t0, encode_ns=t2-t1,
                decode_ns=t3-t2, choose_ns=t4-t3, execute_ns=t5-t4, total_ns=t5-t0)


def benchmark(rounds):
    weights = world(NAME, SEED)
    log = history(NAME, SEED, weights, N)
    panel = tuple(fields(w) for w in weights)
    queries = binary_skills()
    records = []
    for i in range(rounds + 1):
        modes = list(MODES)
        Random(i).shuffle(modes)
        for mode in modes:
            row = cost(mode, log, panel, queries, SEED)
            if i:
                records.append(dict(round=i, **row))
    return records


def report(records):
    print("Median milliseconds by stage. Each stage has a separate median.")
    print("mode          read  encode  decode  choose execute   total")
    for mode in MODES:
        values = [r for r in records if r["mode"] == mode]
        print(f"{mode:11s}", " ".join(
            f"{median(r[field] for r in values)/1e6:7.3f}"
            for field in ("read_ns", "encode_ns", "decode_ns", "choose_ns",
                          "execute_ns", "total_ns")))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the timing record")
    args = parser.parse_args()
    print(platform.system(), platform.release(), sys.version)
    data = benchmark(7)
    report(data)
    if args.write:
        with (ROOT/"timings.csv").open("w", encoding="utf-8", newline="") as output:
            writer = csv.DictWriter(output, fieldnames=list(data[0]), lineterminator="\n")
            writer.writeheader()
            writer.writerows(data)
