"""Independent brute-force checks of the binary singleton protocol."""

from fractions import Fraction
from itertools import combinations, product
from math import comb
from construct_singleton import Singleton


def compositions(n, d):
    if d == 1:
        yield (n,)
    else:
        for a in range(n + 1):
            for rest in compositions(n - a, d - 1):
                yield (a,) + rest


def brute(C, N, M, a, b, eps):
    codec = Singleton(C, (N, M), (a, b), eps)
    tables = [x for x in product(*(range(c + 1) for c in C)) if sum(x) == N - a]
    gaps = []
    for x in tables:
        rank = codec.encode(x)
        assert 0 <= rank < codec.count <= 2**codec.nbits
        gap = [Fraction(a + u, N) - Fraction(b + c - u, M) for c, u in zip(C, x)]
        gaps.append(gap)
        for j, value in enumerate(gap):
            assert -codec.decide(rank, j) * value <= eps
        assert -codec.decide(rank, None) * (Fraction(a, N) - Fraction(b, M)) <= eps
    # The empty query has a public answer common to every table.
    covers = set()
    for rule in product((-1, 1), repeat=len(C)):
        subset = frozenset(i for i, gap in enumerate(gaps)
                           if all(-b * g <= eps for b, g in zip(rule, gap)))
        covers.add(subset)
    for t in range(1, codec.count + 1):
        if any(len(frozenset.union(*fam)) == len(tables) for fam in combinations(covers, t)):
            assert t == codec.count
            return len(tables), codec
    raise AssertionError("codec is infeasible")


def check():
    cases = tables = mixed = 0
    example = None
    for d, N, M in product(range(1, 4), repeat=3):
        for a, b in product(range(N + 1), range(M + 1)):
            for C in compositions(N + M - a - b, d):
                for eps in (0, Fraction(1, 6), Fraction(1, 3), 1):
                    n, codec = brute(C, N, M, a, b, eps)
                    cases += 1
                    tables += n
                    if codec.full and codec.matching:
                        mixed += 1
                        if example is None:
                            example = (C, (N, M), (a, b), eps, codec.labels)
    equal = 0
    for d, c in product(range(1, 10), range(1, 8)):
        if d * c % 2:
            continue
        r = d * c // 2
        for t in range(c + 1):
            codec = Singleton((c,) * d, (r, r), (0, 0), Fraction(t, r))
            h = r // ((c + t) // 2 + 1)
            count = (1 if t >= c else comb(d, d//2) if 2*h < d
                     else sum(comb(d, i) for i in range(d - h, h + 1)))
            assert codec.count == count
            equal += 1
    print(f"PASS singleton exact alternatives {cases}, table visits {tables}")
    print(f"PASS equal columns {equal}, mixed cases {mixed}, first mixed {example}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that checks are enabled.")
    check()

