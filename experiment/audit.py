"""Recompute the main measurements without importing the simulator or its codecs."""

import csv
import json
from bisect import bisect_right
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial, prod
from pathlib import Path
from random import Random


ROOT = Path(__file__).resolve().parent
SUBSETS = sorted((tuple(i for i in range(12) if mask >> i & 1)
                  for mask in range(4096) if mask.bit_count() <= 3),
                 key=lambda s: (len(s), s))


def require(test, label):
    if not test:
        raise AssertionError(label)


def rank_width(c, r):
    # Inclusion-exclusion, independent of the dynamic program.
    terms = [(r, 1)]
    for cap in c:
        terms += [(a-cap-1, -sign) for a, sign in terms if a > cap]
    count = sum(sign * comb(a+11, 11) for a, sign in terms)
    return (count-1).bit_length()


def validate_history(h):
    name, n, seed = h["population"], h["n"], h["seed"]
    for a, (past, future) in enumerate(zip(h["rows"], h["weights"])):
        require(sum(future) == 64 and len(future) == 13, "wrong deployment population")
        rng = Random(f"history/{name}/{seed}/{a}")
        boundaries = list(accumulate(future))
        counts = [0] * len(boundaries)
        for _ in range(n):
            counts[bisect_right(boundaries, rng.randrange(64))] += 1
        require(counts == past, "history disagrees with raw stream")
    x, y = h["rows"]
    c = [a+b for a, b in zip(x[1:], y[1:])]
    k = 2 * n.bit_length() + (comb(sum(c)+11, 11)-1).bit_length()
    require(h["public_bits"] == k, "side cost")
    require(h["payloads"]["rank"] == rank_width(c, n-x[0]), "exact width")
    require(h["direct_bits"] == 2*n.bit_length() + (
        comb(n-x[0]+11, 11)*comb(n-y[0]+11, 11)-1).bit_length(), "direct width")
    return c


def bins(h, c, record):
    """Recreate the allocation using rational widths and explicit bin members."""
    x, y = h["rows"]
    n, budget = h["n"], int(record["B"])
    r, s = n-x[0], n-y[0]
    if h["payloads"]["rank"] <= budget:
        return x[1:], x[1:]
    ranges = [range(max(0, j-s), min(j, r)+1) for j in c]
    b = [1] * 12
    while True:
        options = [(Fraction(len(rg), b[j]), -j) for j, rg in enumerate(ranges)
                   if b[j] < len(rg) and prod(b[:j]+b[j+1:]) * (b[j]+1) <= 2**budget]
        if not options:
            break
        b[-max(options)[1]] += 1
    tag = int.from_bytes(bytes.fromhex(record["blob"]), "little") >> h["public_bits"]
    lo, hi = [], []
    for j, rg in enumerate(ranges):
        digit = (tag // prod(b[j+1:])) % b[j]
        members = [v for i, v in enumerate(rg) if i*b[j]//len(rg) == digit]
        require(x[j+1] in members, "bad digit")
        lo.append(min(members))
        hi.append(max(members))
    require(tag < prod(b), "bad index")
    return lo, hi


def weighted_choice(skill, r, delta, c, bounds):
    gaps = []
    lo, hi = bounds
    for rev in (False, True):
        trial, need = list(lo), r-sum(lo)
        for j in sorted(range(12), key=skill.__getitem__, reverse=rev):
            change = min(need, hi[j]-lo[j])
            trial[j] += change
            need -= change
        require(need == 0, "infeasible interval")
        gaps.append(4*delta+sum(v*(2*i-k) for i, k, v in zip(trial, c, skill)))
    return int(sum(gaps) < 0)


def compute(h, c, record):
    x, y = h["rows"]
    n = h["n"]
    r, delta = n-x[0], x[0]-y[0]
    mode = record["mode"]
    if mode == "bins":
        bounds = bins(h, c, record)
    elif mode == "margins":
        bounds = [0]*12, c
    else:
        bounds = x[1:], x[1:]
    lo, hi = bounds
    sumlo, sumhi = sum(lo), sum(hi)
    total = worst = wrong = hits = retries = better = worse = oracle = full = 0
    witness = -1
    for i, q in enumerate(SUBSETS):
        def get(row):
            return row[0]+sum(row[j+1] for j in q)
        train = tuple(map(get, h["rows"]))
        test = tuple(map(get, h["weights"]))
        a = int(train[1] > train[0])
        lower = max(sum(lo[j] for j in q), r-sumhi+sum(hi[j] for j in q))
        upper = min(sum(hi[j] for j in q), r-sumlo+sum(lo[j] for j in q))
        b = int(delta + lower + upper < sum(c[j] for j in q))
        diff = 4 * (max(train)-train[b])
        total += diff
        if diff > worst:
            worst, witness = diff, i
        wrong += diff > 0
        hits += test[b]
        retries += test[b] - h["weights"][b][0]
        better += test[b] > test[a]
        worse += test[b] < test[a]
        oracle += max(test)
        full += test[a]
    require(oracle == h["oracle"] and full == h["full"], "binary comparator")
    skill = [0] * 12
    for v, j in h["draw"]:
        skill[j] = v
    require(sum(v>0 for v in skill) == 3 and max(skill) <= 3, "fractional query")
    def weighted(row):
        return sum(i*j for i, j in zip(row, [4]+skill))
    train = tuple(map(weighted, h["rows"]))
    test = tuple(map(weighted, h["weights"]))
    a = int(train[1] > train[0])
    b = weighted_choice(skill, r, delta, c, bounds)
    require(max(test) == h["draw_oracle"] and test[a] == h["draw_full"], "draw comparator")
    return dict(emp4=total, worst4=worst, witness=witness, wrong=wrong, hits=hits,
                retries=retries, better=better, worse=worse, draw_action=b,
                draw_emp4=max(train)-train[b], draw_hits=test[b],
                draw_retries=test[b]-4*h["weights"][b][0])


def audit():
    histories = json.loads((ROOT/"histories.json").read_text(encoding="utf-8"))["histories"]
    index = {(h["population"], h["n"], h["seed"]): (h, validate_history(h))
             for h in histories}
    require(len(index) == len(histories) == 256, "history manifest")
    for n in (64, 512):
        totals = [c for h, c in index.values() if h["n"] == n]
        raw = sum(10*sum(c) for c in totals)
        ordered = sum((factorial(sum(c))//prod(map(factorial, c))-1).bit_length()
                      for c in totals)
        print(f"N={n}, mean raw failure field bytes {raw/len(totals):.3f}, "
              f"ordered-label rank width given totals {ordered/len(totals):.3f} bits")
    frames = set()
    totals = {}
    with (ROOT/"trials.csv").open(encoding="utf-8", newline="") as source:
        for row in csv.DictReader(source):
            key = row["population"], int(row["n"]), int(row["seed"])
            h, c = index[key]
            mode, b = row["mode"], int(row["B"])
            require((key, mode, b) not in frames, "duplicate record")
            frames.add((key, mode, b))
            if mode == "success":
                width = 2*h["n"].bit_length()
            elif mode == "direct":
                width = h["direct_bits"]
            else:
                width = h["public_bits"]+h["payloads"].get(mode, b)
            blob = bytes.fromhex(row["blob"])
            require(len(blob) == int(row["bytes"]) == (width+7)//8, "frame bytes")
            require(width == int(row["frame_bits"]), "frame width")
            require(int.from_bytes(blob, "little") < (1 << width), "overflow")
            if mode not in ("bins", "margins", "rank"):
                continue
            expected = compute(h, c, row)
            for k, v in expected.items():
                require(v == int(row[k]), (key, mode, b, k, v, row[k]))
            tag = h["n"], mode, b
            if tag not in totals:
                totals[tag] = [0]*7
            metrics = (1, len(blob), expected["emp4"], expected["hits"],
                       h["oracle"], expected["draw_emp4"], expected["draw_hits"])
            totals[tag] = [a+b for a, b in zip(totals[tag], metrics)]
    require(len(frames) == 9728 and len(totals) == 12, "frame manifest")
    print("N mode B | bytes, empirical loss (pp), success (%), oracle (%),",
          "single empirical loss (pp), single success (%)")
    for (n, mode, b), (k, size, emp, hits, oracle, single, draw) in sorted(totals.items()):
        require(k == 128, "missing histories")
        print(n, mode, b, "|", *(f"{v:.6f}" for v in (
            size/k, 100*emp/(4*n*k*299), 100*hits/(64*k*299), 100*oracle/(64*k*299),
            100*single/(4*n*k), 100*draw/(256*k))))
    print("Verified 9,728 frame widths and 1,536 sets of decision metrics.")


if __name__ == "__main__":
    audit()
