"""Independent rational checks of fractional.build using affine upper bounds.

For every pair, orient the two desired gaps in both possible ways. A convex
combination of the oriented gaps dominates their minimum. On each support
the largest such affine function is explicit. Minimize this upper bound over
the mixing parameter and check against the witnesses from fractional.build.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod

import fractional


def upper(a, b, support):
    """Upper bound for max_v min(g_a(v), -g_b(v)), support contained in S."""
    mixing = {Fraction(0), Fraction(1)}
    for j in support:
        if a[j] + b[j]:
            q = Fraction(b[j], a[j] + b[j])
            if 0 < q < 1:
                mixing.add(q)
    bounds = []
    for q in mixing:
        u, v = q.numerator, q.denominator - q.numerator
        best = u*a[-1] - v*b[-1]
        best += sum(max(0, u*a[j] - v*b[j]) for j in support)
        bounds.append(Fraction(best, q.denominator))
    return min(bounds)


def limits(c, n, s, k, rows):
    size = prod(n)
    dim = len(c)
    supports = list(combinations(range(dim), min(dim, k)))
    a = []
    for row in rows:
        y = [v - x for v, x in zip(c, row)]
        slopes = [size * (Fraction(i, n[0]) - Fraction(j, n[1])) for i, j in zip(row, y)]
        assert all(x.denominator == 1 for x in slopes)
        a.append(tuple(map(int, slopes)) + (-sum(map(int, slopes)),))
    assert all(row[-1] == n[1]*s[0] - n[0]*s[1] for row in a)
    pairs = {}
    for i, j in combinations(range(len(rows)), 2):
        value = max(upper(a[x], a[y], support)
                    for x, y in ((i, j), (j, i)) for support in supports)
        pairs[i, j] = max(Fraction(0), value / size)
    return pairs


def colors(n, edges):
    """Independent cover by subsets, using only tiny instances."""
    together = [(1 << i) + (1 << j) for i, j in edges]
    choices = [m for m in range(1, 1 << n) if all((m & e) != e for e in together)]

    @lru_cache(None)
    def opt(m):
        if not m:
            return 0
        pivot = m & -m
        return 1 + min(opt(m ^ a) for a in choices if a & pivot and a & m == a)
    return opt((1 << n) - 1)


def true_gap(v, row, c, n, s):
    y = [u - x for u, x in zip(c, row)]
    p, q = [Fraction(b + sum(x*w for x, w in zip(r, v)), a)
            for a, b, r in zip(n, s, (row, y))]
    return p - q


def audit(c, n, s):
    d = len(c)
    tokens = [j for j, count in enumerate(c) for _ in range(count)]
    rows = sorted({tuple(chosen.count(j) for j in range(d))
                   for chosen in combinations(tokens, n[0] - s[0])})
    count = witnesses = pairs = sharp = 0
    previous = None
    for k in range(d + 2):
        cutoffs = limits(c, n, s, k, rows)
        if k >= d and k > 0:
            assert previous == cutoffs
        previous = cutoffs
        levels = sorted(set(cutoffs.values()) | {Fraction(0), Fraction(1)})
        # Intersections have denominator at most 2*prod(n) before rescaling
        # scores. Choose a rational tolerance just below each positive bound.
        # Explicitly require that the returned witness attains the bound.
        step = Fraction(1, 8 * prod(n)**4)
        nearby = {v - min(step, v/2): v for v in cutoffs.values() if v > 0}
        exact = set()
        tests = set(levels) | {(a+b)/2 for a, b in zip(levels, levels[1:])} | set(nearby)
        for eps in sorted(tests):
            sol = fractional.build(c, n, s, k, eps)
            expected = {pair for pair, val in cutoffs.items() if val > eps}
            assert set(sol["witnesses"]) == expected
            assert list(sol["encoder"]) == rows
            assert colors(len(rows), expected) == sol["messages"]
            for (i, j), v in sol["witnesses"].items():
                assert sum(bool(x) for x in v) <= k
                assert all(0 <= x <= 1 for x in v) and sum(0 < x < 1 for x in v) <= 1
                g1, g2 = (true_gap(v, rows[x], c, n, s) for x in (i, j))
                assert g1*g2 < 0 and min(abs(g1), abs(g2)) > eps
                if nearby.get(eps) == cutoffs[i, j]:
                    assert min(abs(g1), abs(g2)) == cutoffs[i, j]
                    exact.add((i, j))
                for x, gap in ((i, g1), (j, g2)):
                    assert sol["decoder"](sol["encoder"][rows[x]], v) == int(gap < 0)
                witnesses += 1
                if d == 2:
                    assert all((x, y) in expected for x in range(i + 1)
                               for y in range(j, len(rows)))
            count += 1
            pairs += len(cutoffs)
        assert exact == {pair for pair, val in cutoffs.items() if val > 0}
        sharp += len(exact)
    return count, pairs, witnesses, sharp


def boundaries():
    count = 0
    for m in range(1, 21):
        n = m + 1
        for k in (1, 2):
            for delta, expect in [(0, m+1), (Fraction(1, m+1), m+1), (Fraction(1, m), m)]:
                sol = fractional.build((m, m+1), (n, n), (1, 0), k, Fraction(delta, n))
                assert sol["messages"] == expect
                if delta < Fraction(1, m):
                    for i in range(m):
                        z = 2*i-m
                        v = (Fraction(1, -z-1), 0) if z <= -2 else (0, Fraction(1, z+2))
                        g = [1 + (2*j-m)*v[0] - (2*j-m+1)*v[1] for j in (i, i+1)]
                        assert g[0] == -g[1] and abs(g[0]) > delta
                    for v in product((0, 1), repeat=2):
                        required = [set(), set()]
                        for i in range(n):
                            z = 2*i-m
                            gap = 1 + z*v[0] - (z+1)*v[1]
                            if abs(gap) > delta:
                                required[int(z >= 0)].add(gap > 0)
                        assert all(len(s) <= 1 for s in required)
                    assert m > delta  # the second singleton forces both signs
                count += 1
    return count


def checks():
    counts = [0, 0, 0, 0]
    cases = 0
    for c in [(), (0,), (3,), (0, 2), (1, 1), (2, 3), (4, 4), (1, 2, 1),
              (0, 1, 2, 1), (2, 1, 1, 1), (1, 1, 0, 1, 1)]:
        for r in range(sum(c)+1):
            for s in [(1, 1), (1 + r % 2, 2 + r % 3), (2, 0), (0, 0)]:
                n = (r+s[0], sum(c)-r+s[1])
                if not min(n):
                    continue
                result = audit(c, n, s)
                counts = [a+b for a, b in zip(counts, result)]
                cases += 1
    print("public margins", cases)
    print("protocols, pair tests, strict witnesses, attained bounds", counts)
    print("two-type unequal-baseline boundaries", boundaries())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    checks()

