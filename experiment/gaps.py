"""Post-protocol check. Exact decisions without retaining public margins."""

import csv
import json
from itertools import product
from math import comb, prod
from pathlib import Path

from archive import Plan, bits, composition, composition_index, pack, unpack
from dates import binary_skills, scores4


ROOT = Path(__file__).resolve().parent


def gap_plan(d):
    # Equal exposures make the success gap recoverable from the failure gap.
    return Plan(-4 * sum(d), d)


def padded_width(n, m):
    return m + bits(comb(2*n+m, m))


def padded(d, n):
    """One sign per state, then a stars-and-bars rank of magnitudes and slack."""
    mask = sum(int(v < 0) << i for i, v in enumerate(d))
    magnitudes = tuple(map(abs, d))
    slack = 2*n - sum(magnitudes)
    if slack < 0:
        raise ValueError("invalid magnitudes")
    code = (composition_index(magnitudes + (slack,)) << len(d)) | mask
    return code.to_bytes((padded_width(n, len(d))+7)//8, "little")


def read_padded(data, n, m):
    index, mask = divmod(int.from_bytes(data, "little"), 1 << m)
    counts = composition(index, 2*n, m+1)
    return tuple(-a if mask >> j & 1 else a for j, a in enumerate(counts[:-1]))


def blocks(n, m):
    for p in range(min(m, n)+1):
        for q in range(min(m-p, n)+1):
            bases = (comb(m, p), comb(m-p, q), comb(n, p), comb(n, q))
            yield p, q, bases, prod(bases)


def compact_width(n, m):
    return bits(sum(size for _, _, _, size in blocks(n, m)))


def subset_index(indices):
    return sum(comb(v, i+1) for i, v in enumerate(indices))


def read_subset(index, size, k):
    gaps = composition(index, size-k, k+1)
    current = -1
    output = []
    for gap in gaps[:-1]:
        current += gap+1
        output.append(current)
    return output


def magnitude_index(values, n):
    slack = n-sum(values)
    if slack < 0:
        raise ValueError("one sign uses more than n failures")
    return composition_index(tuple(v-1 for v in values) + (slack,))


def compact(d, n):
    """Encode positive and negative supports, then each side's magnitudes."""
    m = len(d)
    positive = [i for i, v in enumerate(d) if v > 0]
    other = [v for v in d if v <= 0]
    negative = [i for i, v in enumerate(other) if v < 0]
    offset = 0
    for p, q, bases, size in blocks(n, m):
        if (p, q) == (len(positive), len(negative)):
            values = (subset_index(positive), subset_index(negative),
                      magnitude_index([v for v in d if v > 0], n),
                      magnitude_index([-v for v in d if v < 0], n))
            code = offset + pack(values, bases)
            return code.to_bytes((compact_width(n, m)+7)//8, "little")
        offset += size
    raise ValueError("invalid support")


def read_compact(data, n, m):
    code = int.from_bytes(data, "little")
    for p, q, bases, size in blocks(n, m):
        if code < size:
            i, j, a, b = unpack(code, bases)
            d = [0]*m
            for pos, value in zip(read_subset(i, m, p), composition(a, n-p, p+1)):
                d[pos] = value+1
            other = [pos for pos, v in enumerate(d) if v == 0]
            for neg, value in zip(read_subset(j, m-p, q), composition(b, n-q, q+1)):
                d[other[neg]] = -value-1
            return tuple(d)
        code -= size
    raise ValueError("unused code")


def tiny():
    for n, m in ((1, 2), (3, 3), (4, 4)):
        valid = [x for x in product(range(n+1), repeat=m) if sum(x) <= n]
        observed = {tuple(i-j for i, j in zip(x, y)) for x, y in product(valid, repeat=2)}
        codes = set()
        for d in observed:
            code = compact(d, n)
            if read_compact(code, n, m) != d or read_padded(padded(d, n), n, m) != d:
                raise AssertionError("tiny round-trip failure")
            codes.add(int.from_bytes(code, "little"))
        if codes != set(range(len(observed))):
            raise AssertionError("tiny ranking has gaps")


def check():
    tiny()
    with (ROOT/"trials.csv").open(encoding="utf-8", newline="") as file:
        direct = {(r["population"], int(r["seed"]), int(r["n"])): int(r["bytes"])
                  for r in csv.DictReader(file) if r["mode"] == "direct"}
    records = json.loads((ROOT/"histories.json").read_text(encoding="utf-8"))["histories"]
    sizes = {}
    for h in records:
        n, rows = h["n"], h["rows"]
        d = tuple(a-b for a, b in zip(rows[0][1:], rows[1][1:]))
        m = len(d)
        data = padded(d, n)
        small = compact(d, n)
        if read_compact(small, n, m) != d or read_padded(data, n, m) != d:
            raise AssertionError("archive mismatch")
        plan = gap_plan(read_padded(data, n, m))
        for skill in binary_skills() + (h["draw"],):
            a, b = scores4(rows, skill)
            if plan.choose(skill) != int(a < b):
                raise AssertionError("choice or tie mismatch")
        totals = sizes.setdefault(n, [0]*4)
        totals[0] += 1
        totals[1] += len(data)
        totals[2] += len(small)
        totals[3] += direct[h["population"], h["seed"], n]
    print("All reconstructed differences and all decisions agree, including ties.")
    for n, (k, a, b, c) in sorted(sizes.items()):
        print(f"N={n}, {k} histories, {k*300} decisions")
        print(f"signs + slack {padded_width(n, m)} bits ({a/k:g} bytes), "
              f"rank {compact_width(n, m)} bits ({b/k:g} bytes), direct rows {c/k:g} bytes")


if __name__ == "__main__":
    check()
