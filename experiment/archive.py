"""Two-source bounded messages. The query is only an input to Plan.choose."""

from dataclasses import dataclass
from math import comb, lcm, prod


EXACT = ("pairs", "signed", "rank")
BOUNDED = ("bins", "midpoint", "fixed", "columns", "pairs_head",
           "gap_head", "sample", "sign")


def bits(count):
    if count < 1:
        raise ValueError("empty alphabet")
    return (count - 1).bit_length()


def pack(values, bases):
    index = 0
    for value, base in zip(values, bases, strict=True):
        if not 0 <= value < base:
            raise ValueError("symbol outside alphabet")
        index = index * base + value
    return index


def unpack(index, bases):
    out = []
    for base in reversed(bases):
        index, value = divmod(index, base)
        out.append(value)
    if index:
        raise ValueError("unused index")
    return tuple(reversed(out))


def composition_count(total, size):
    return comb(total + size - 1, size - 1)


def composition_index(row):
    """Combinatorial number system on the positions of separators."""
    n, index = 0, 0
    for i, value in enumerate(row[:-1], 1):
        n += value
        index += comb(n + i - 1, i)
    return index


def composition(index, total, size):
    n, row = total, []
    for i in reversed(range(1, size)):
        lo, hi = 0, n + 1
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if comb(mid + i - 1, i) <= index:
                lo = mid
            else:
                hi = mid
        index -= comb(lo + i - 1, i)
        row.append(n - lo)
        n = lo
    if index:
        raise ValueError("unused composition")
    return (n,) + tuple(reversed(row))


@dataclass(frozen=True)
class Totals:
    n: int
    s: tuple
    c: tuple

    @property
    def r(self):
        return self.n - self.s[0]

    @property
    def side_bits(self):
        return 2 * bits(self.n + 1) + bits(composition_count(sum(self.c), len(self.c)))

    @property
    def direct_bits(self):
        """An alternate full table without materializing public column totals."""
        return 2 * bits(self.n + 1) + bits(prod(
            composition_count(self.n - s, len(self.c)) for s in self.s))

    def ranges(self):
        lower = tuple(max(0, v - self.n + self.s[1]) for v in self.c)
        widths = tuple(min(v, self.r) - l + 1 for v, l in zip(self.c, lower))
        return lower, widths


def direct_encoding(t, x):
    """Condition on the two success counts only. Include them in the frame."""
    b = bits(t.n + 1)
    y = tuple(c-a for a, c in zip(x, t.c))
    bases = tuple(composition_count(t.n - s, len(x)) for s in t.s)
    index = pack((composition_index(x), composition_index(y)), bases)
    data = t.s[0] + (t.s[1] << b) + (index << (2*b))
    return data.to_bytes((t.direct_bits + 7) // 8, "little")


def read_direct(blob, n, m):
    data = int.from_bytes(blob, "little")
    base = 1 << bits(n + 1)
    data, s0 = divmod(data, base)
    data, s1 = divmod(data, base)
    bases = tuple(composition_count(n-s, m) for s in (s0, s1))
    a, b = unpack(data, bases)
    return (s0, s1), composition(a, n-s0, m), composition(b, n-s1, m)


def side_index(t):
    b = bits(t.n + 1)
    return t.s[0] + (t.s[1] << b) + (composition_index(t.c) << (2 * b))


def read_side(data, n, m):
    b = bits(n + 1)
    data, s0 = divmod(data, 1 << b)
    data, s1 = divmod(data, 1 << b)
    total = 2 * n - s0 - s1
    data, code = divmod(data, 1 << bits(composition_count(total, m)))
    return Totals(n, (s0, s1), composition(code, total, m)), data


def solutions(t):
    """Suffix counts for ranking all compatible first rows by lexicographic order."""
    dp = [[1] + [0] * t.r]
    for cap in reversed(t.c):
        prev, running, row = dp[-1], 0, []
        for k in range(t.r + 1):
            running += prev[k]
            if k > cap:
                running -= prev[k - cap - 1]
            row.append(running)
        dp.append(row)
    return dp[::-1]


def row_rank(t, x, dp):
    rank, r = 0, t.r
    for a, suffix in zip(x, dp[1:]):
        rank += sum(suffix[r-a+1:r+1])
        r -= a
    return rank


def unrank(t, rank, dp):
    out, r = [], t.r
    for cap, suffix in zip(t.c, dp[1:]):
        for a in range(min(cap, r) + 1):
            if rank < suffix[r-a]:
                out.append(a)
                r -= a
                break
            rank -= suffix[r-a]
        else:
            raise ValueError("unused rank")
    return tuple(out)


def allocation(method, widths, budget, columns=None):
    """Public schedule. Each column gets a contiguous interval partition."""
    cap = 1 << budget
    if method == "fixed":
        q = 1
        while prod((w + q - 1) // q for w in widths) > cap:
            q += 1
        return tuple((w + q - 1) // q for w in widths), q
    if method == "columns":
        used, bases = 1, [1] * len(widths)
        for j in sorted(range(len(widths)), key=lambda j: -columns[j]):
            if used * widths[j] <= cap:
                used *= widths[j]
                bases[j] = widths[j]
        return tuple(bases), None
    if method == "sign":
        # With budget >= m the remaining bits are deliberately unused.
        return tuple(2 if j < budget else 1 for j in range(len(widths))), None
    bases, used = [1] * len(widths), 1
    while True:
        # Split a widest column again. Break equal ratios by state ID.
        best = None
        for j, (w, b) in enumerate(zip(widths, bases)):
            if b < w and used // b * (b + 1) <= cap:
                if best is None or w * bases[best] > widths[best] * b:
                    best = j
        if best is None:
            return tuple(bases), None
        used = used // bases[best] * (bases[best] + 1)
        bases[best] += 1


def sparse(widths, budget):
    """Count supports of size h, weighting each by its alphabet product."""
    m = len(widths)
    dp = [[1] + [0] * m]
    for w in reversed(widths):
        prev = dp[-1]
        dp.append([1] + [prev[i] + w * prev[i-1] for i in range(1, m + 1)])
    size = max(h for h, count in enumerate(dp[-1]) if count <= 1 << budget)
    return size, dp[::-1]


def sparse_id(t, x, method, lower, widths, budget):
    h, dp = sparse(widths, budget)
    def priority(j):
        a, b = x[j], t.c[j] - x[j]
        return -max(a, b) if method == "pairs_head" else -abs(a - b)
    support = set(sorted(range(len(widths)), key=priority)[:h])
    index = 0
    for j in sorted(support):
        index += dp[j+1][h] + (x[j] - lower[j]) * dp[j+1][h-1]
        h -= 1
    return index


def intervals(t, method, budget, index):
    lower, widths = t.ranges()
    lo, hi = list(lower), [a + w - 1 for a, w in zip(lower, widths)]
    if method in ("pairs_head", "gap_head"):
        h, dp = sparse(widths, budget)
        for j, w in enumerate(widths):
            if index >= dp[j+1][h]:
                value, index = divmod(index - dp[j+1][h], dp[j+1][h-1])
                lo[j] = hi[j] = lower[j] + value
                h -= 1
        if h or index:
            raise ValueError("unused sparse index")
    elif method != "margins":
        bases, q = allocation(method, widths, budget, t.c)
        for j, (z, b, w) in enumerate(zip(unpack(index, bases), bases, widths)):
            if method == "sign" and b == 2:
                if z:
                    hi[j] = min(hi[j], (t.c[j] - 1) // 2)
                else:
                    lo[j] = max(lo[j], (t.c[j] + 1) // 2)
            elif q:
                lo[j] += z * q
                hi[j] = min(hi[j], lo[j] + q - 1)
            elif method != "sign":
                hi[j] = lo[j] + ((z + 1) * w - 1) // b
                lo[j] += (z * w + b - 1) // b
    return tuple(lo), tuple(hi)


@dataclass(frozen=True)
class Plan:
    delta: int  # direct successes, scaled by 4 and any common denominator
    diff: tuple  # initial signed counts
    room: tuple = ()
    unused_capacity: int = 0
    remaining_mass: int = 0

    def choose(self, skill):
        """Skill = positive (quarter units, state) entries, nondecreasing by units."""
        score = self.delta + sum(v * self.diff[j] for v, j in skill)
        if self.room:
            need = max(0, sum(self.room[j] for _, j in skill) - self.unused_capacity)
            free = self.remaining_mass
            for v, j in skill:
                added = min(need, self.room[j])
                need -= added
                score += v * added
            for v, j in reversed(skill):
                added = min(free, self.room[j])
                free -= added
                score += v * added
        return int(score < 0)


def sample_plan(t, bases, values):
    # Expand the within-column sample. Use the public row sum as a control variate.
    sizes = tuple(b - 1 for b in bases)
    d = lcm(2, *(h for h in sizes if h))
    fit = [c * y * (d // h) if h else c * (d // 2)
           for c, h, y in zip(t.c, sizes, values)]
    total = max(1, sum(t.c))
    shift = d * t.r - sum(fit)
    diff = tuple((2 * x - d * c) * total + 2 * shift * c for x, c in zip(fit, t.c))
    return Plan(4 * (t.s[0] - t.s[1]) * d * total, diff)


def layout(t, method, budget):
    if method == "margins":
        return method, 0, None
    if method == "pairs":
        return method, bits(prod(t.ranges()[1])), None
    if method == "signed":
        return method, len(t.c) * bits(2 * t.n + 1), None
    dp = solutions(t)
    width = bits(dp[0][t.r])
    if method == "rank" or width <= budget:
        return "rank", width if method == "rank" else budget, dp
    if method not in BOUNDED:
        raise ValueError(method)
    return method, budget, None


def encode(t, x, method, budget=0, rng=None):
    mode, width, dp = layout(t, method, budget)
    lower, widths = t.ranges()
    if mode == "margins":
        index = 0
    elif mode == "rank":
        index = row_rank(t, x, dp)
    elif mode == "signed":
        index = pack([2*a - c + t.n for a, c in zip(x, t.c)],
                     [1 << bits(2*t.n+1)] * len(x))
    elif mode == "pairs":
        index = pack([a-l for a, l in zip(x, lower)], widths)
    elif mode in ("pairs_head", "gap_head"):
        index = sparse_id(t, x, mode, lower, widths, budget)
    else:
        bases, q = allocation(mode, widths, budget, t.c)
        values = []
        for a, c, l, w, b in zip(x, t.c, lower, widths, bases):
            if mode == "sample":
                draw = rng.sample(range(c), b - 1)
                value = sum(i < a for i in draw)
            elif mode == "sign":
                value = int(b == 2 and 2 * a < c)
            elif q:
                value = (a - l) // q
            else:
                value = (a - l) * b // w
            values.append(value)
        index = pack(values, bases)
    if not 0 <= index < (1 << width):
        raise ValueError("payload too long")
    data = (index << t.side_bits) | side_index(t)
    return data.to_bytes((width + t.side_bits + 7) // 8, "little")


def decode(blob, n, m, method, budget=0):
    t, index = read_side(int.from_bytes(blob, "little"), n, m)
    mode, width, dp = layout(t, method, budget)
    if len(blob) != (width + t.side_bits + 7) // 8 or index >= (1 << width):
        raise ValueError("incorrect frame")
    delta = 4 * (t.s[0] - t.s[1])
    if mode == "signed":
        values = unpack(index, [1 << bits(2*n+1)] * m)
        return Plan(delta, tuple(a - n for a in values))
    if mode == "sample":
        bases, _ = allocation(mode, t.ranges()[1], budget)
        return sample_plan(t, bases, unpack(index, bases))
    if mode == "rank":
        x = unrank(t, index, dp)
        return Plan(delta, tuple(2*a-c for a, c in zip(x, t.c)))
    if mode == "pairs":
        lower, widths = t.ranges()
        return Plan(delta, tuple(2*(a+l)-c for a, l, c in zip(unpack(index, widths), lower, t.c)))
    lo, hi = intervals(t, mode, budget, index)
    if mode == "midpoint":
        return Plan(delta, tuple(a+b-c for a, b, c in zip(lo, hi, t.c)))
    return Plan(delta, tuple(2*a-c for a, c in zip(lo, t.c)),
                tuple(b-a for a, b in zip(lo, hi)), sum(hi)-t.r, t.r-sum(lo))
