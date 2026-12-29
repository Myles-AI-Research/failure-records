"""High-tolerance sign probes for a table with equal row totals.

All arithmetic is integral or rational. This small reference implementation
searches the deterministic seed space explicitly. A large search can be slow.
"""
from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb


def labels(q):
    """No nonempty sum of at most four *different* labels is zero over F2."""
    used, out = {0}, []
    for _ in range(q):
        word = 1
        while word in used:
            word += 1
        used.add(word)
        for i, a in enumerate(out):
            used.add(word ^ a)
            for b in out[:i]:
                used.add(word ^ a ^ b)
        out.append(word)
    return tuple(out)


class Probe:
    def __init__(self, c, k, eta):
        self.c = tuple(c)
        self.r, rem = divmod(sum(c), 2)
        if rem or not self.r or min(c) < 0 or not 1 <= k <= len(c):
            raise ValueError("invalid margins or query bound")
        if not 0 < eta <= Fraction(1,128):
            raise ValueError("use 0 < eta <= 1/128")
        self.eta = eta = Fraction(eta)
        self.k = k
        self.h = eta * self.r
        m = min(k, self.r)
        order = sorted(range(len(c)), key=lambda j: -c[j])[:m]
        self.idle = sum(c[j] for j in order) <= self.r - self.h
        if self.idle:
            self.w = self.b = 0
            return
        q = min(m, ceil((128 * eta * m)**2))
        self.cols = order[:q]
        n = sum(c[j] for j in self.cols)
        self.b = ceil((32 * self.h/n)**2*q)
        assert 1 <= self.b <= q
        self.w = sum(comb(q, i) for i in range(4)).bit_length()
        self.keys = labels(q)
        assert max(self.keys) < 1 << self.w

    def signs(self, seed):
        if not 0 <= seed < 1 << self.w:
            raise ValueError("seed too large")
        return tuple(1 - 2*((a & seed).bit_count() % 2) for a in self.keys)

    def sums(self, seed, vector):
        ans = [0] * self.b
        for i, (j, z) in enumerate(zip(self.cols, self.signs(seed), strict=True)):
            ans[i % self.b] += z * vector[j]
        return ans

    def encode(self, x, shared=None):
        """With shared=None search all seeds. Otherwise send a trial index."""
        if len(x) != len(self.c) or sum(x) != self.r or any(
                not 0 <= a <= b for a, b in zip(x, self.c)):
            raise ValueError("row outside margins")
        if self.idle:
            return 0
        delta = [2*a-b for a, b in zip(x, self.c)]
        seeds = range(1 << self.w) if shared is None else shared
        best = -1
        for i, seed in enumerate(seeds):
            values = self.sums(seed, delta)
            score = sum(map(abs, values))
            if score > best:
                word = (i << self.b) | sum(1 << j for j, a in enumerate(values) if a < 0)
                best = score
            if best > 2*self.h:
                break
        if best < 0:
            raise ValueError("empty list of seeds")
        return word

    def decide(self, word, v, shared=None):
        if len(v) != len(self.c) or any(not 0 <= a <= 1 for a in v) or sum(
                a != 0 for a in v) > self.k:
            raise ValueError("invalid skill")
        if self.idle:
            return 1
        index = word >> self.b
        seed = index if shared is None else shared[index]
        vals = self.sums(seed, [b*(2*a-1) for b, a in zip(self.c, v)])
        return 1 if sum(-a if word >> j & 1 else a for j, a in enumerate(vals)) >= 0 else -1


def check():
    from exact import tables
    from functools import reduce
    from operator import xor
    from random import Random
    rng = Random(974)
    for q in range(1, 26):
        for size in range(1, 5):
            assert all(reduce(xor, s) != 0 for s in combinations(labels(q), size))
    actions = forced = 0
    for c in [(1,)*6, (2,2,1,1), (1,2,3,4), (2,)*4]:
        for k in range(1, len(c)+1):
            pr = Probe(c, k, Fraction(1,128))
            for x in tables(c, pr.r):
                word = pr.encode(x)
                assert 0 <= word < 1 << (pr.w + pr.b)
                for v in product([0, Fraction(1,2), 1], repeat=len(c)):
                    if sum(z != 0 for z in v) > k:
                        continue
                    gap = sum((2*a-b)*z for a,b,z in zip(x,c,v))
                    assert -pr.decide(word, v)*gap <= pr.r - pr.h
                    forced += int(abs(gap) > pr.r - pr.h)
                    actions += 1
    # A larger, nonintegral margin. Vary the orientation and the public masses.
    for q in (11, 29, 88):
        weights = [rng.randrange(30, 201) for _ in range(q)]
        pr = Probe(tuple(weights*2), q, Fraction(1,128))
        for _ in range(20):
            s = [rng.randrange(2) for _ in weights]
            x = tuple(a*b for a,b in zip(weights*2, s+[1-z for z in s]))
            word = pr.encode(x)
            check_seeds = [rng.randrange(1 << pr.w) for _ in range(13)]
            random_word = pr.encode(x, check_seeds)
            assert random_word.bit_length() <= pr.b + 4
            for sig in (-1, 1):
                v = [Fraction(999,1000) if (a>0) == (sig==1) else 0 for a in x]
                assert pr.decide(word,v) == sig
                actions += 1
                forced += 1
    print(f"Probe checks passed on {actions} actions including {forced} forced choices")


if __name__ == "__main__":
    check()
