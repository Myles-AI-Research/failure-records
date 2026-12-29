"""Audit the total-byte experiment from saved histories and frames only."""
import csv
import json
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, sqrt
from pathlib import Path
from statistics import variance

ROOT = Path(__file__).resolve().parent
D = 12
SUBSETS = [(0,)+q for k in range(4) for q in combinations(range(1, D+1), k)]


def count(c):
    # Sum out the negative support by Vandermonde's identity.
    return sum(comb(D, i)*comb(c, i)*comb(c+D-i, D-i) for i in range(D+1))


@cache
def capacity(n, mode, size):
    limit = 1 << (8*size - 2*(mode == "scales"))
    cost = (lambda h: comb(h+D, D)**2) if mode == "rows" else count
    return max(h for h in range(n+1) if cost(h) <= limit)


def positions(index, k, top):
    # Greedily peel the last position from a combinatorial number.
    assert 0 <= index < comb(top, k)
    out = []
    for i in range(k, 0, -1):
        top -= 1
        while comb(top, i) > index:
            top -= 1
        index -= comb(top, i)
        out.append(top)
    return out[::-1]


def gaps(points):
    return [j-i for i, j in zip([-1]+points, points)]


def read_row(index, c):
    return [s-1 for s in gaps(positions(index, D, c+D)+[c+D])]


def read_diff(index, c):
    assert 0 <= index < count(c)
    p = 0
    while index >= (size := comb(D, p)*comb(c, p)*comb(c+D-p, D-p)):
        index -= size
        p += 1
    q = 0
    while index >= (size := comb(D, p)*comb(c, p)*comb(D-p, q)*comb(c, q)):
        index -= size
        q += 1
    index, neg = divmod(index, comb(c, q))
    index, pos = divmod(index, comb(c, p))
    a, b = divmod(index, comb(D-p, q))
    plus = positions(a, p, D)
    rest = [i for i in range(D) if i not in plus]
    digit = [0]*D
    for j, x in zip(plus, gaps(positions(pos, p, c))):
        digit[j] = x
    for j, y in zip(positions(b, q, D-p), gaps(positions(neg, q, c))):
        digit[rest[j]] = -y
    return [-sum(digit)]+digit


def rounded(row, n, h):
    # Rank remainders by counting strict predecessors, including ties by index.
    base = [h*v//n for v in row]
    need = h*sum(row)//n - sum(base)
    keys = [(h*v % n, -j) for j, v in enumerate(row)]
    return [v + (sum(w > key for w in keys) < need) for v, key in zip(base, keys)]


def diff(rows):
    return [a-b for a, b in zip(*rows)]


def verify_frame(record, rows):
    n, mode, size = record["n"], record["mode"], record["budget"]
    a = diff(rows)
    blob = bytes.fromhex(record["frame"])
    value = int.from_bytes(blob, "little")
    radius = Fraction(42, 13)
    if mode == "variable":
        value, tag = divmod(value, 4)
        c = n >> tag
        mass = sum(map(abs, a))//2
        assert c == min(n >> i for i in range(4) if n >> i >= mass)
        size = ((4*count(c)-1).bit_length()+7)//8
        z, h, err = read_diff(value, c), n, 0
        assert z == a
    else:
        c = capacity(n, mode, size)
        if mode == "rows":
            both = [read_row(v, c) for v in divmod(value, comb(c+D, D))]
            assert both == [rounded(r, n, c) for r in rows]
            z, h, err = diff(both), c, 2*radius
        elif mode == "truncate":
            z, h, err = read_diff(value, c), c, D
            assert z[1:] == [int(Fraction(v*h, n)) for v in a[1:]]
        else:
            base = c - int(radius)
            scales = [base, min(2*base, n), min(4*base, n), n]
            tag = 0
            if mode == "scales":
                value, tag = divmod(value, 4)
                assert tag == max(i for i, h in enumerate(scales)
                                  if sum(map(abs, rounded(a, n, h))) <= 2*c)
            z, h, err = read_diff(value, c), scales[tag], radius
            assert z == rounded(a, n, h)
    assert record["size"] == len(blob) == size and record["h"] == h
    assert sum(z) == 0 and sum(abs(h*x-n*y) for x, y in zip(a, z)) <= 2*n*err
    assert Fraction(record["bound"]) == min(1, Fraction(err, h))
    return z


def evidence(history):
    rows, weights = history["rows"], history["weights"]
    def outcomes(q):
        return [sum(row[j] for j in q) for row in rows+weights]
    census = [(q, *outcomes(q)) for q in SUBSETS]
    draw = [0]*4 + [j+1 for v, j in history["draw"] for _ in range(v)]
    return history, census, (draw, *outcomes(draw))


def verify(record, history, census, draw):
    z = verify_frame(record, history["rows"])
    old = [r[0] for r in history["weights"]]
    losses, hits, retries = [], 0, 0
    for q, a, b, x, y in census:
        choose = int(sum(z[j] for j in q) < 0)
        losses.append(4*(max(a, b)-(a, b)[choose]))
        hits += (x, y)[choose]
        retries += (x, y)[choose]-old[choose]
    q, a, b, x, y = draw
    choose = int(sum(z[j] for j in q) < 0)
    single = max(a, b)-(a, b)[choose]
    peak = max(losses)
    assert max(peak, single) <= Fraction(record["bound"])*4*record["n"]
    return dict(emp4=sum(losses), worst4=peak, wrong=len(losses)-losses.count(0),
                witness=losses.index(peak) if peak else -1, hits=hits, retries=retries,
                draw_hits=(x, y)[choose], draw_emp4=single, draw_retries=(x, y)[choose]-4*old[choose])


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    data = json.loads((ROOT/"histories.json").read_text(encoding="utf-8"))["histories"]
    cases = {(r["n"], r["population"], r["seed"]): evidence(r) for r in data}
    groups, seen = defaultdict(list), set()
    with (ROOT/"extension.csv").open(encoding="utf-8", newline="") as file:
        for line in csv.DictReader(file):
            row = {k: v if k in ("mode", "population", "bound", "frame") else int(v)
                   for k, v in line.items()}
            n, name, seed, mode, size = (row[k] for k in ("n","population","seed","mode","budget"))
            ref = ((count(n)-1).bit_length()+7)//8
            assert (mode == "variable" and size == 0) or (
                mode in ("rows", "truncate", "balanced", "scales") and 1 <= ref-size <= 3)
            key = n, name, seed, mode, size
            assert key not in seen
            seen.add(key)
            for k, v in verify(row, *cases[n, name, seed]).items():
                assert row[k] == v, (key, k, v, row[k])
            groups[n, mode, size].append(row)
    assert len(data) == len(cases) == 256 and len(seen) == 3328
    print("N method budget avg/max bytes h=N perfect wrong regret_pp se_pp peak_pp binary% draw%")
    for (n, mode, size), group in groups.items():
        totals = lambda k: sum(r[k] for r in group)
        by_pop = defaultdict(list)
        for r in group:
            by_pop[r["population"]].append(r["emp4"])
        assert len(by_pop) == 4 and all(len(g) == 32 for g in by_pop.values())
        unit = 100/(4*n*299)
        se = sqrt(sum(variance(g) for g in by_pop.values())/32)*unit/4
        print(n, mode, size, f"{totals('size')/128:.3f}/{max(r['size'] for r in group)}",
              sum(r["h"] == n for r in group), sum(r["wrong"] == 0 for r in group),
              totals("wrong"), f"{totals('emp4')*unit/128:.5f} {se:.5f}",
              f"{max(r['worst4'] for r in group)*25/n:.4f}",
              f"{totals('hits')*100/(128*64*299):.5f} {totals('draw_hits')*100/(128*256):.5f}")
    print("Verified 3,328 messages and 998,400 decisions.")


if __name__ == "__main__":
    main()
