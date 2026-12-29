"""Small deterministic checks from the row-pair definition, no Monte Carlo."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod

from construct import Bins, PublicSample, Signs, dot, sign


def rows(d, r):
    if d == 1:
        yield (r,)
    else:
        for c in range(r + 1):
            for rest in rows(d - 1, r - c):
                yield (c,) + rest


def gap(x, y, v):
    return sum(a * u for a, u in zip(x, v)) - sum(b * u for b, u in zip(y, v))


def check_deterministic():
    bin_tests = sign_tests = 0
    for d, r in [(1, 1), (2, 3), (3, 2), (4, 2)]:
        skills = list(product([0, Fraction(1, 2), 1], repeat=d))
        binary = [v for v in skills if Fraction(1, 2) not in v]
        for q in (1, 2, tuple(1 + j % 3 for j in range(d))):
            for tighten in (False, True):
                groups = defaultdict(list)
                for x, y in product(rows(d, r), repeat=2):
                    C = tuple(a + b for a, b in zip(x, y))
                    codec = Bins(C, q, tighten=tighten)
                    rank = codec.encode(x)
                    assert 0 <= rank < codec.count <= 2**codec.nbits
                    groups[(C, rank)].append((x, y))
                for (C, rank), group in groups.items():
                    codec = Bins(C, q, tighten=tighten)
                    for v in skills:
                        values = [gap(x, y, v) for x, y in group]
                        assert codec.interval(rank, v) == (min(values), max(values))
                        chosen = codec.decide(rank, v)
                        losses = [max(0, -b*g) for b, g in
                                  ((1, min(values)), (-1, max(values)))]
                        worst = max(0, max(-chosen * g for g in values))
                        assert worst == min(losses)
                        e = tuple(t - 1 for t in codec.q)
                        bound = (min(sum(v), d//2) * (q - 1)
                                 if isinstance(q, int) else sum(e))
                        assert worst <= bound
                        if v in binary:
                            direct = codec.direct(rank, v)
                            bound = min(dot(e, v), sum(e) - dot(e, v))
                            assert max(-direct * g for g in values) <= bound
                        bin_tests += len(values)
        for x, y in product(rows(d, r), repeat=2):
            C = tuple(a + b for a, b in zip(x, y))
            for k in range(1, d + 1):
                codec = Signs(C, k)
                rank = codec.encode(x)
                assert 0 <= rank < codec.count <= 2**codec.nbits
                w = codec.reconstruct(rank)
                for v in binary:
                    if sum(v) <= k:
                        assert sign(dot(v, w)) == sign(gap(x, y, v))
                        sign_tests += 1
    return bin_tests, sign_tests


class Tape:
    def __init__(self, seq):
        self.seq = iter(seq)

    def randrange(self, n):
        v = next(self.seq)
        assert 0 <= v < n
        return v


def tapes(sizes):
    probability = Fraction(1, prod(sizes))
    for seq in product(*(range(s) for s in sizes)):
        yield Tape(seq), probability


def check_randomized():
    checks = trials = 0
    # All light, all heavy, and genuine mixed cases with unequal populations.
    for x, y, m in [
        ((1, 0, 1), (0, 2, 0), 1),
        ((0, 1), (1, 0), 3),
        ((2, 1, 0, 1), (2, 0, 2, 0), 2),
        ((2, 1, 0, 1), (1, 0, 2, 1), 3),
    ]:
        d = len(x)
        C = tuple(a + b for a, b in zip(x, y))
        codec = PublicSample(C, m)
        outcomes = defaultdict(Fraction)
        for public, p in tapes([codec.R] * codec.samples):
            draws = codec.draw(public)
            private_sizes = [codec.T] * len(codec.heavy) + [C[j] for j in draws]
            for private, q in tapes(private_sizes):
                rank = codec.encode(x, draws, private)
                assert 0 <= rank < codec.count <= 2**codec.nbits
                outcomes[(rank, draws)] += p * q
                trials += 1
        assert sum(outcomes.values()) == 1
        skills = list(product([0, 1], repeat=d))
        skills.append(tuple(Fraction(j, d) for j in range(d)))
        for v in skills:
            masses = defaultdict(Fraction)
            for (rank, draws), p in outcomes.items():
                masses[codec.estimate(rank, draws, v)] += p
            exact = gap(x, y, v)
            assert sum(g * p for g, p in masses.items()) == exact
            k = sum(t != 0 for t in v)
            limit = Fraction(codec.T**2 * min(k, m), m**2)
            var = sum((g - exact)**2 * p for g, p in masses.items())
            assert var <= limit
            if exact:
                wrong = sum(p for g, p in masses.items() if sign(g) * exact < 0)
                assert wrong * (limit + exact**2) <= limit
            checks += 1
    return trials, checks


def example():
    # Two tables share the same rank, even with both margins known.
    C = (2, 2, 2, 2)
    q = 3
    x, y = (2, 2, 0, 0), (0, 0, 2, 2)
    S = (0, 0, 1, 1)
    c = Bins(C, q)
    assert c.nbits == 0 and c.encode(x) == c.encode(y)
    assert c.interval(c.encode(x), S) == (-4, 4)
    assert c.decide(c.encode(x), S) == 1 and gap(x, y, S) == -4
    # For an uneven shape the marginal constraints can strictly help.
    C = (1, 1, 2)
    x = (0, 0, 2)
    c = Bins(C, 2)
    rank = c.encode(x)
    S = (0, 1, 0)
    assert c.interval(rank, S) == (-1, -1)
    assert c.direct(rank, S) == 1 and c.decide(rank, S) == -1
    # Positive scalar copies have identical decision signs but different values.
    C = (12, 12)
    x, z = (7, 5), (10, 2)
    assert Signs(C, 2).encode(x) == Signs(C, 2).encode(z)
    assert Bins(C, 1).encode(x) != Bins(C, 1).encode(z)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that checks are enabled.")
    example()
    bins, signs = check_deterministic()
    trials, queries = check_randomized()
    print(f"PASS bins {bins}, exact binary signs {signs}")
    print(f"PASS public coin joint outcomes {trials}, moment checks {queries}")

