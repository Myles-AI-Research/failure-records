"""Two-action codecs with public failure counts. Python standard library only.

Both private rows have total r. Column counts C, order and tuning parameters
are public. All gaps are counts, before division by the common exposure.
A positive decision selects the first action. All checks use exact arithmetic.
"""

from fractions import Fraction
from itertools import combinations
from math import comb, prod


def pack(digits, radices):
    place, rank = 1, 0
    for digit, base in zip(digits, radices, strict=True):
        if not 0 <= digit < base:
            raise ValueError("digit outside alphabet")
        rank += place * digit
        place *= base
    return rank


def unpack(rank, radices):
    digits = []
    for base in radices:
        rank, digit = divmod(rank, base)
        digits.append(digit)
    if rank:
        raise ValueError("rank outside alphabet")
    return tuple(digits)


def sign(a):
    return 1 if a >= 0 else -1


def dot(v, x):
    return sum(a * b for a, b in zip(v, x, strict=True))


class Margins:
    def __init__(self, C):
        self.C = tuple(C)
        self.d = len(self.C)
        self.T = sum(self.C)
        self.r = self.T // 2
        if any(not isinstance(c, int) or c < 0 for c in self.C):
            raise ValueError("invalid column count")
        if self.T % 2 or self.T == 0:
            raise ValueError("expected positive even total")

    def check(self, x):
        if len(x) != self.d or sum(x) != self.r or any(
            not isinstance(a, int) or not 0 <= a <= c
            for a, c in zip(x, self.C)
        ):
            raise ValueError("row inconsistent with public margins")

    @property
    def nbits(self):
        return (self.count - 1).bit_length()


class Bins(Margins):
    """One positive integer width per state. Set tighten=False for the
    unshifted code proved in Quantize.lean. By default intersect each
    coordinate range with the public row-sum constraints.
    """

    def __init__(self, C, q, *, tighten=True):
        super().__init__(C)
        self.q = (q,) * self.d if isinstance(q, int) else tuple(q)
        if len(self.q) != self.d or any(
            not isinstance(t, int) or t < 1 for t in self.q
        ):
            raise ValueError("invalid bin widths")
        self.L = tuple(max(0, c - self.r) if tighten else 0 for c in self.C)
        self.U = tuple(min(c, self.r) if tighten else c for c in self.C)
        self.radices = tuple(
            (u - l) // t + 1 for l, u, t in zip(self.L, self.U, self.q)
        )
        self.count = prod(self.radices)

    def encode(self, x):
        self.check(x)
        return pack(((a-l)//t for a, l, t in zip(x, self.L, self.q)), self.radices)

    def box(self, rank):
        z = unpack(rank, self.radices)
        lo = tuple(l + t * a for l, t, a in zip(self.L, self.q, z))
        hi = tuple(min(u, b + t - 1) for u, b, t in zip(self.U, lo, self.q))
        if not sum(lo) <= self.r <= sum(hi):
            raise ValueError("rank has no consistent table")
        return lo, hi

    def direct(self, rank, v):
        """Binary-query midpoint or flipped complement, as in the Lean proof."""
        if any(t not in (0, 1) for t in v):
            raise ValueError("binary skills required")
        lo, _ = self.box(rank)
        e = tuple(t - 1 for t in self.q)
        flip = 2 * dot(v, e) > sum(e)
        s = tuple(1 - t for t in v) if flip else v
        delta = 2 * dot(s, lo) + dot(s, e) - dot(s, self.C)
        return -sign(delta) if flip else sign(delta)

    def interval(self, rank, v):
        """Exact feasible gap range for rational skills in [0,1]."""
        lo, hi = self.box(rank)
        base = dot(v, lo)
        order = sorted(range(self.d), key=v.__getitem__)

        def extreme(indices):
            value, left = base, self.r - sum(lo)
            for j in indices:
                take = min(left, hi[j] - lo[j])
                value += v[j] * take
                left -= take
            return 2 * value - dot(v, self.C)

        return extreme(order), extreme(reversed(order))

    def decide(self, rank, v):
        return sign(sum(self.interval(rank, v)))


def pivot_rows(rows, d):
    """Reduced row echelon form with a final right-hand side column."""
    a = [list(map(Fraction, row)) for row in rows]
    pivots = []
    for j in range(d):
        k = len(pivots)
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        a[k] = [v / a[k][j] for v in a[k]]
        for i in range(len(a)):
            if i != k and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[k])]
        pivots.append(j)
    return a[:len(pivots)], pivots


def combination_rank(indices):
    return sum(comb(i, j) for j, i in enumerate(indices, 1))


def combination_unrank(n, k, rank):
    if not 0 <= rank < comb(n, k):
        raise ValueError("invalid combination rank")
    result = []
    for j in range(k, 0, -1):
        lo, hi = j - 1, n
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if comb(mid, j) <= rank:
                lo = mid
            else:
                hi = mid
        result.append(lo)
        rank -= comb(lo, j)
        n = lo
    return tuple(reversed(result))


class Signs(Margins):
    """Exact code for binary queries. Exponential query enumeration."""

    def __init__(self, C, k):
        super().__init__(C)
        if not 1 <= k <= self.d:
            raise ValueError("invalid support size")
        self.k = k
        self.sets = tuple(
            S for t in range(1, k + 1) for S in combinations(range(self.d), t)
        )
        self.count = (1 << self.d) * comb(len(self.sets), self.d)

    def row(self, j, label):
        return [int(i in self.sets[j]) for i in range(self.d)] + [label]

    def encode(self, x):
        self.check(x)
        d = self.d
        w = [Fraction((d + 1) * (2 * a - c) + 1) for a, c in zip(x, self.C)]
        labels = [sign(sum(w[i] for i in S)) for S in self.sets]
        active = []
        for _ in range(d):
            a, pivots = pivot_rows([self.row(j, labels[j]) for j in active], d)
            free = next(i for i in range(d) if i not in pivots)
            u = [Fraction(i == free) for i in range(d)]
            for j, row in zip(pivots, a, strict=True):
                u[j] = -row[free]
            # The singleton {free} makes the step finite in this direction.
            direction = -labels[free]
            options = []
            for j, S in enumerate(self.sets):
                speed = -direction * labels[j] * sum(u[i] for i in S)
                if speed > 0:
                    slack = labels[j] * sum(w[i] for i in S) - 1
                    options.append((slack / speed, j))
            step, j = min(options)
            active.append(j)
            w = [v + direction * step * t for v, t in zip(w, u)]
        active.sort()
        label_bits = sum((labels[j] > 0) << i for i, j in enumerate(active))
        return (combination_rank(active) << d) + label_bits

    def reconstruct(self, rank):
        indices = combination_unrank(len(self.sets), self.d, rank >> self.d)
        rows = [self.row(j, 1 if rank & (1 << i) else -1)
                for i, j in enumerate(indices)]
        a, pivots = pivot_rows(rows, self.d)
        if len(pivots) != self.d:
            raise ValueError("dependent certificate")
        return tuple(row[-1] for row in a)

    def decide(self, rank, v):
        if any(t not in (0, 1) for t in v) or sum(v) > self.k:
            raise ValueError("expected a binary skill within the support limit")
        return sign(dot(v, self.reconstruct(rank)))


class PublicSample(Margins):
    """Pointwise guarantee for fixed skills in [0,1]. The public sample
    indices are independent of x and v. Supply independent sources with
    a randrange method. The theorem assumes ideal uniform random draws.
    """

    def __init__(self, C, m):
        super().__init__(C)
        if not isinstance(m, int) or m < 1:
            raise ValueError("invalid sample count")
        self.m = m
        self.heavy = tuple(j for j, c in enumerate(self.C)
                           if self.d <= m or c * m >= self.T)
        self.light = tuple(j for j, c in enumerate(self.C)
                           if self.d > m and 0 < c * m < self.T)
        self.R = sum(self.C[j] for j in self.light)
        self.samples = m if self.R else 0
        self.radices = tuple(1 + (m * self.C[j] + self.T - 1) // self.T
                             for j in self.heavy) + (2,) * self.samples
        self.count = prod(self.radices)

    def draw(self, public):
        result = []
        for _ in range(self.samples):
            p = public.randrange(self.R)
            for j in self.light:
                if p < self.C[j]:
                    result.append(j)
                    break
                p -= self.C[j]
        return tuple(result)

    def encode(self, x, draws, private):
        self.check(x)
        if len(draws) != self.samples:
            raise ValueError("invalid public sample count")
        digits = []
        for j in self.heavy:
            a, b = divmod(self.m * x[j], self.T)
            digits.append(a + int(private.randrange(self.T) < b))
        for j in draws:
            digits.append(int(private.randrange(self.C[j]) < x[j]))
        return pack(digits, self.radices)

    def estimate(self, rank, draws, v):
        z = unpack(rank, self.radices)
        n = len(self.heavy)
        value = sum(
            (2 * self.T * digit - self.m * self.C[j]) * v[j]
            for j, digit in zip(self.heavy, z[:n], strict=True)
        ) + self.R * sum(
            (2 * digit - 1) * v[j] for j, digit in zip(draws, z[n:], strict=True)
        )
        return Fraction(value, self.m)

    def decide(self, rank, draws, v):
        return sign(self.estimate(rank, draws, v))

