"""Optimal deterministic messages for small two-row failure tables."""
from itertools import combinations, product
from fractions import Fraction
from math import prod
import json


def tables(c, r):
    """Enumerate first rows. Public column counts determine the second row."""
    if min(c, default=0) < 0 or not 0 <= r <= sum(c):
        raise ValueError("inconsistent margins")
    return [x for x in product(*(range(n + 1) for n in c)) if sum(x) == r]


def questions(d, k):
    return [s for j in range(min(k, d) + 1) for s in combinations(range(d), j)]


def conflicts(gaps, tol):
    needed = [(sum(1 << j for j, g in enumerate(row) if g > tol),
               sum(1 << j for j, g in enumerate(row) if g < -tol))
              for row in gaps]
    return [sum(1 << j for j, (a, b) in enumerate(needed) if (p & b) or (q & a))
            for p, q in needed]


def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits -= bit


def optimum(adj):
    """Branch on colors in use and at most one fresh color."""
    n = len(adj)
    if not n:
        raise ValueError("empty instance")
    best = list(range(n))
    clique = []
    for i in sorted(best, key=lambda i: -adj[i].bit_count()):
        if all((adj[i] >> j) & 1 for j in clique):
            clique.append(i)
    lower = len(clique)
    upper = n
    current = [-1] * n
    forbidden = [0] * n

    def visit(todo, count):
        nonlocal upper, best
        if count >= upper or upper == lower:
            return
        if not todo:
            best = current[:]
            upper = count
            return
        i = max(indices(todo), key=lambda j: (forbidden[j].bit_count(),
                                             (todo & adj[j]).bit_count()))
        for col in indices(((1 << min(count + 1, upper - 1)) - 1) & ~forbidden[i]):
            rest = todo ^ (1 << i)
            neighbors = [j for j in indices(rest & adj[i]) if not forbidden[j] >> col & 1]
            current[i] = col
            for j in neighbors:
                forbidden[j] |= 1 << col
            visit(rest, max(count, col + 1))
            for j in neighbors:
                forbidden[j] ^= 1 << col
            current[i] = -1
            if upper == lower:
                return

    visit((1 << n) - 1, 0)
    assert all(best[i] != best[j] for i in range(n) for j in indices(adj[i]))
    return upper, best, clique


def solve(c, n, s, k, eps=0):
    """Return a two-action codec. Use Fraction, integer or string tolerances."""
    c, n, s = tuple(c), tuple(n), tuple(s)
    if len(n) != 2 or len(s) != 2:
        raise ValueError("exactly two actions required")
    if any(type(x) is not int for x in (*c, *n, *s, k)):
        raise TypeError("use integer counts and support")
    if not isinstance(eps, (int, Fraction, str)):
        raise TypeError("use an exact tolerance, e.g. Fraction(1, 3) or '1/3'")
    eps = Fraction(eps)
    if min(n) < 1 or any(not 0 <= b <= a for a, b in zip(n, s)):
        raise ValueError("invalid exposures")
    if sum(c) != sum(n) - sum(s) or k < 0 or eps < 0:
        raise ValueError("invalid public data")
    rows = tables(c, n[0] - s[0])
    skills = questions(len(c), k)
    scale = prod(n)
    gaps = [[(s[0] + sum(x[j] for j in skill)) * n[1] -
             (s[1] + sum(c[j] - x[j] for j in skill)) * n[0]
             for skill in skills] for x in rows]
    tol = eps * scale
    count, enc, clique = optimum(conflicts(gaps, tol))
    dec = [[0] * len(skills) for _ in range(count)]
    for i, row in enumerate(gaps):
        for j, g in enumerate(row):
            if g < -tol:
                dec[enc[i]][j] = 1
    worst = max((g if dec[enc[i]][j] else -g, i, j)
                for i, row in enumerate(gaps) for j, g in enumerate(row))
    assert max(0, worst[0]) <= tol
    return dict(tables=rows, skills=skills, counts=count, encoder=enc, decoder=dec,
                clique=clique, worst=str(Fraction(max(0, worst[0]), scale)),
                witness=worst[1:])


def frontier(c, n, s, k):
    rows = tables(c, n[0] - s[0])
    points = []
    last = None
    for z in range(prod(n) + 1):
        if n[0] == n[1] and z % n[0]:
            continue
        eps = Fraction(z, prod(n))
        result = solve(c, n, s, k, eps)
        m = result["counts"]
        if m != last:
            points.append(dict(regret=str(eps), messages=m, bits=(m-1).bit_length(),
                               clique=len(result["clique"])))
            last = m
        if m == 1:
            break
    return dict(columns=c, exposures=n, successes=s, k=k, tables=len(rows),
                exact_table_bits=(len(rows)-1).bit_length(), frontier=points)


def examples():
    for c, n, s in [((1, 1), (2, 2), (1, 1)), ((2,)*4, (4,)*2, (0,)*2),
                    ((3,)*4, (8,)*2, (2,)*2), ((4,)*4, (8,)*2, (0,)*2),
                    ((1,)*6, (3,)*2, (0,)*2), ((2,)*5, (5,)*2, (0,)*2),
                    ((1, 2, 2, 3), (5, 6), (2, 1))]:
        for k in sorted({1, 2, len(c)}):
            yield frontier(c, n, s, k)


if __name__ == "__main__":
    print(json.dumps(list(examples()), indent=2))
