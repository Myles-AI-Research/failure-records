"""Two equal failure totals, an agreed alphabet and no public column counts.

Python 3.10+ standard library. Counts and query weights use exact arithmetic.
The tolerance delta is in *counts*, so use delta = epsilon * exposure.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, isqrt, prod


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rational(x):
    require(isinstance(x, (int, Fraction, str)), "use integers, Fraction or a rational string")
    return Fraction(x)


def bit_width(count):
    return (count - 1).bit_length()


def write(index, count):
    require(0 <= index < count, "out-of-range message")
    return index.to_bytes((bit_width(count) + 7) // 8, "big")


def read(blob, count):
    require(len(blob) == (bit_width(count) + 7) // 8, "wrong frame length")
    index = int.from_bytes(blob, "big")
    require(index < count, "unused index")
    return index


def comp_count(total, length):
    return comb(total + length - 1, length - 1)


def rank_comp(row):
    """Lexicographic rank among nonnegative tuples with this length and sum."""
    total = sum(row)
    rank = 0
    for length, first in zip(range(len(row), 1, -1), row):
        rank += comp_count(total, length) - comp_count(total-first, length)
        total -= first
    return rank


def unrank_comp(rank, total, length):
    require(0 <= rank < comp_count(total, length), "bad composition rank")
    result = []
    for size in range(length, 1, -1):
        count = comp_count(total, size)
        low, high = 0, total+1
        while high - low > 1:
            mid = (low+high)//2
            if count - comp_count(total-mid, size) <= rank:
                low = mid
            else:
                high = mid
        rank -= count - comp_count(total-low, size)
        result.append(low)
        total -= low
    return tuple(result) + (total,)


def subset_rank(indices, size):
    points = (-1,) + tuple(indices) + (size,)
    return rank_comp([b-a-1 for a, b in zip(points, points[1:])])


def subset(rank, size, k):
    pos, result = -1, []
    for skipped in unrank_comp(rank, size-k, k+1)[:-1]:
        pos += skipped + 1
        result.append(pos)
    return result


def blocks(d, r):
    """Generate blocks of nonzero differences by mass and support sizes."""
    for t in range(1, r+1):
        for p in range(1, min(d-1, t)+1):
            for q in range(1, min(d-p, t)+1):
                bases = (comb(d, p), comb(d-p, q), comb(t-1, p-1), comb(t-1, q-1))
                yield (t, p, q), bases


@lru_cache(maxsize=128)
def exact_count(d, r):
    # The all-zero vector has its own index. This enumerator is for small d and r.
    return 1 + sum(prod(bases) for _, bases in blocks(d, r))


def exact_index(diff, r):
    if not any(diff):
        return 0
    d = len(diff)
    positive = [j for j, v in enumerate(diff) if v > 0]
    rest = [v for v in diff if v <= 0]
    negative = [j for j, v in enumerate(rest) if v < 0]
    t = sum(v for v in diff if v > 0)
    key = t, len(positive), len(negative)
    offset = 1
    for block, bases in blocks(d, r):
        if block == key:
            digits = (subset_rank(positive, d), subset_rank(negative, len(rest)),
                      rank_comp([v-1 for v in diff if v > 0]),
                      rank_comp([-v-1 for v in diff if v < 0]))
            rank = 0
            for digit, base in zip(digits, bases):
                rank = rank*base + digit
            return offset + rank
        offset += prod(bases)
    raise ValueError("infeasible signed counts")


def exact_diff(index, d, r):
    if index == 0:
        return (0,)*d
    index -= 1
    for (t, p, q), bases in blocks(d, r):
        if index < prod(bases):
            digits = []
            for base in reversed(bases):
                index, value = divmod(index, base)
                digits.append(value)
            b, a, neg, pos = digits
            out = [0]*d
            for j, u in zip(subset(pos, d, p), unrank_comp(a, t-p, p)):
                out[j] = 1+u
            rest = [j for j, v in enumerate(out) if not v]
            for j, u in zip(subset(neg, d-p, q), unrank_comp(b, t-q, q)):
                out[rest[j]] = -1-u
            return tuple(out)
        index -= prod(bases)
    raise ValueError("bad signed rank")


def round_side(row, step):
    """Optional variant. Redistribute whole units lost by elementwise flooring."""
    digits = [v//step for v in row]
    missing = sum(row)//step - sum(digits)
    order = sorted(range(len(row)), key=lambda j: -(row[j] % step))
    for j in order[:missing]:
        digits[j] += 1
    return digits


@dataclass(frozen=True)
class Codec:
    d: int
    r: int
    k: int
    delta: Fraction
    method: str = "weak"

    def __post_init__(self):
        require(all(isinstance(v, int) for v in (self.d, self.r, self.k))
                and 0 <= self.k <= self.d and self.d >= 1 and self.r >= 0,
                "invalid alphabet, resource or support")
        object.__setattr__(self, "delta", rational(self.delta))
        require(self.delta >= 0, "negative tolerance")
        require(self.method in ("weak", "direct", "balanced"), "unknown codec")

    @property
    def idle(self):
        return not self.k or self.d == 1 or self.delta >= self.r

    @property
    def step(self):
        return 1 if self.idle or self.method == "direct" else 1 + self.delta//self.k

    @property
    def alphabet(self):
        if self.idle:
            return 1
        if self.method == "weak":
            return comp_count(2*self.r//self.step, 2*self.d+1)
        return exact_count(self.d, self.r//self.step)

    @property
    def bits(self):
        return bit_width(self.alphabet)

    @property
    def bytes(self):
        return (self.bits+7)//8

    def encode(self, x, y):
        for row in (x, y):
            require(len(row) == self.d and all(isinstance(v, int) and v >= 0 for v in row)
                    and sum(row) == self.r, "expected integer rows of common mass r")
        if self.idle:
            return b""
        diff = tuple(a-b for a, b in zip(x, y))
        if self.method == "weak":
            z = tuple(max(v, 0)//self.step for v in diff)
            z += tuple(max(-v, 0)//self.step for v in diff)
            slack = 2*self.r//self.step - sum(z)
            code = rank_comp(z+(slack,))
        else:
            if self.method == "balanced":
                pos = round_side([max(v, 0) for v in diff], self.step)
                neg = round_side([max(-v, 0) for v in diff], self.step)
                diff = tuple(a-b for a, b in zip(pos, neg))
            code = exact_index(diff, self.r//self.step)
        return write(code, self.alphabet)

    def decode(self, blob):
        code = read(blob, self.alphabet)
        if self.idle:
            return (0,)*self.d
        if self.method == "weak":
            row = unrank_comp(code, 2*self.r//self.step, 2*self.d+1)
            return tuple(row[j]-row[j+self.d] for j in range(self.d))
        return exact_diff(code, self.d, self.r//self.step)

    def decide(self, blob, skill):
        v = tuple(map(rational, skill))
        require(len(v) == self.d and sum(w != 0 for w in v) <= self.k
                and all(0 <= w <= 1 for w in v), "query outside class")
        gap = sum(w*z for w, z in zip(v, self.decode(blob)))
        return 0 if gap >= 0 else 1


def small_checks():
    """Enumerate rows directly, with no public-column restrictions."""
    pairs = frames = decisions = 0
    levels = (0, Fraction(1, 2), 1)
    for d, r in ((1, 2), (2, 0), (2, 3), (3, 4), (4, 3)):
        rows = [x for x in product(range(r+1), repeat=d) if sum(x) == r]
        diffs = {}
        for x, y in product(rows, repeat=2):
            pairs += 1
            diffs[tuple(a-b for a, b in zip(x, y))] = x, y
        require(len(diffs) == exact_count(d, r), "wrong direct alphabet")
        for i, row in enumerate(rows):
            require(rank_comp(row) == i and unrank_comp(i, r, d) == row, "bad rank")
        for k in range(d+1):
            queries = [q for q in product(levels, repeat=d) if sum(v != 0 for v in q) <= k]
            thresholds = {Fraction(0), Fraction(r), Fraction(r, 2)}
            if r:
                thresholds.add(Fraction(2*r-1, 2))
            for delta in sorted(thresholds):
                for method in ("direct", "weak", "balanced"):
                    codec = Codec(d, r, k, delta, method)
                    for diff, (x, y) in diffs.items():
                        msg = codec.encode(x, y)
                        z = codec.decode(msg)
                        frames += 1
                        require(len(msg) == codec.bytes, "wrong physical length")
                        if not codec.idle:
                            require(max(abs(a-codec.step*b) for a, b in zip(diff, z))
                                    < codec.step, "digit error")
                        if method == "balanced":
                            require(sum(z) == 0, "unbalanced rounding")
                        for query in queries:
                            actual = sum((a-b)*w for a, b, w in zip(x, y, query))
                            choice = int(sum(u*w for u, w in zip(z, query)) < 0)
                            require((actual if choice else -actual) <= delta, "forced error")
                            decisions += 1
    c = Codec(3, 4, 2, 2)
    require(c.decide(c.encode((0, 1, 3), (4, 0, 0)), (1, 0, 0)) == 1, "sign")
    # A tie in the quantized score may lose exactly delta.
    require(c.decide(c.encode((0, 0, 4), (1, 1, 2)), (1, 1, 0)) == 0, "boundary")
    print(f"Checked {pairs} row pairs, {frames} frames and {decisions} decisions.")


def rounding_bounds():
    """Check the switch between the two hash bounds using exact squared scales."""
    cases = unsigned = signed = exact = boundary = 0
    for k, r in product((2, 3, 7, 16, 31, 257), (1, 2, 17, 1024, 2**23)):
        for alpha in map(Fraction, ("0", "1/4096", "1/128", "1/2", "7/8", "2047/2048")):
            u2 = min(Fraction(r*r), k/alpha**2, 1/alpha**4) if alpha else Fraction(r*r)
            scaled = 512**2*u2
            root = isqrt(scaled.numerator//scaled.denominator)
            s = min(r, root + int(root*root < scaled))
            require(u2 <= s*s, "wrong rounded sample scale")
            if s == r:
                exact += 1
            else:
                risk = min(k/(alpha*s)**2, 8/(alpha**2*s))
                require(risk <= Fraction(1, 64), "rounding bound")
            w = k/max(Fraction(1), alpha*alpha*u2)
            require(1 <= w <= k and w*w*u2 >= k*k, "w bound")
            if alpha*alpha*u2 <= 1:
                unsigned += 1
                boundary += int(alpha*alpha*u2 == 1)
                require(w == k and Fraction(96*s*k, 4608*k*s) == Fraction(1, 48),
                        "plain hash")
            else:
                signed += 1
                variance = 384*k/(2**20*w)
                require(16*variance/(alpha*s)**2 <= Fraction(3, 512), "signed hash")
                require(Fraction(192, 4000) < Fraction(1, 8), "query mesh")
            cases += 1
    print(f"Hash scales: {cases} cases, {unsigned} unsigned ({boundary} at equality), "
          f"{signed} signed, {exact} with exact digits.")


def variance_witness():
    """The reversed ordered pairs matter even for three equal unit entries."""
    # All query weights and all digits are one. The estimate is the sum
    # over buckets of the squared signed occupancy.
    for buckets in (1, 2, 3, 5):
        errors = []
        for h in product(range(buckets), repeat=3):
            for sig in product((-1, 1), repeat=3):
                totals = [0]*buckets
                for j, b in enumerate(h):
                    totals[b] += sig[j]
                errors.append(sum(v*v for v in totals)-3)
        require(sum(errors) == 0, "biased signed estimator")
        var = Fraction(sum(e*e for e in errors), len(errors))
        require(var*buckets == 12 and 9 < var*buckets <= 18, "ordered pair bound")
    print("Signed variance witness: 12/b for b = 1, 2, 3, 5. The bound 9/b fails.")


def review_existing():
    """Optional sibling script checks. No solver imports on the standalone path."""
    import exact
    import probes

    # For tiny tables enumerate *every* response vector and solve the resulting
    # cover by a shortest-path search on subsets, without conflict graph logic.
    calls = actions = 0
    for c, n, s in (((1, 1), (3, 3), (2, 2)), ((1, 2, 1), (2, 3), (0, 1)),
                    ((2, 2, 2), (3, 3), (0, 0)), ((2, 1, 0), (5, 1), (2, 1)),
                    ((0, 0), (4, 7), (4, 7)), ((), (1, 1), (1, 1))):
        d = len(c)
        rows = [[u for u in product(range(1+total), repeat=d) if sum(u) == total]
                for total in (n[0]-s[0], n[1]-s[1])]
        pairs = [(x, y) for x, y in product(*rows)
                 if tuple(a+b for a, b in zip(x, y)) == c]
        for k in range(d+1):
            skills = [z for z in product((0, 1), repeat=d) if sum(z) <= k]
            def score(row, skill, a):
                return Fraction(s[a]+sum(i*j for i, j in zip(row, skill)), n[a])
            gaps = [[score(x, v, 0)-score(y, v, 1) for v in skills] for x, y in pairs]
            levels = {abs(v) for row in gaps for v in row} | {Fraction(0)}
            for eps in levels | {e/2 for e in levels}:
                covers = set()
                for response in product((0, 1), repeat=len(skills)):
                    covers.add(sum(1 << i for i, row in enumerate(gaps)
                                   if all((g if a else -g) <= eps
                                          for g, a in zip(row, response))))
                target, size, seen = (1 << len(pairs))-1, 0, {0}
                while target not in seen:
                    seen = {a | b for a in seen for b in covers}
                    size += 1
                    require(size <= len(pairs), "cover missing a history")
                result = exact.solve(c, n, s, k, eps)
                require(size == result["counts"], "response cover mismatch")
                costs = []
                for x, word in zip(result["tables"], result["encoder"]):
                    i = next(i for i, p in enumerate(pairs) if p[0] == x)
                    for support, action in zip(result["skills"], result["decoder"][word]):
                        v = tuple(int(j in support) for j in range(d))
                        g = gaps[i][skills.index(v)]
                        costs.append(max(0, g if action else -g))
                        actions += 1
                require(max(costs) == Fraction(result["worst"]) <= eps, "regret")
                calls += 1
    print(f"Independent response enumeration: {calls} cases and {actions} actions.")
    # A strict threshold and a shared-tape counterexample.
    eta = Fraction(1, 128)
    require(probes.Probe((127, 127, 2), 1, eta).idle, "equality should be idle")
    require(not probes.Probe((128, 127, 1), 1, eta).idle, "missed a forced query")
    p = probes.Probe((1,)*4, 2, eta)
    x, v = (1, 0, 1, 0), (0, 1, 0, 1)
    bad = [0]*13
    require(p.decide(p.encode(x, bad), v, bad) == 1, "bad tape example")
    require(p.decide(p.encode(x), v) == -1, "deterministic seed search")
    passed = 0
    for seed in range(1 << p.w):
        word = p.encode(x, [seed])
        passed += int(p.decide(word, v, [seed]) == -1)
    require(2*passed == 1 << p.w, "seed frequency")
    print("Probe equality and bad-tape checks passed. Half of the single trials fail.")


def costs():
    print("d r k | exact bits/bytes | first delta saving bits, then bytes")
    for d, r, k in ((2, 8, 2), (4, 4, 3), (12, 48, 3), (12, 384, 3),
                    (12, 48, 12), (64, 8, 2), (64, 8, 8)):
        direct = Codec(d, r, k, 0, "direct")
        print(d, r, k, "|", f"{direct.bits}/{direct.bytes}", end=" |")
        for method in ("weak", "balanced"):
            def first(metric):
                for delta in range(0, r, k):
                    test = Codec(d, r, k, delta, method)
                    if getattr(test, metric) < getattr(direct, metric):
                        return f"{delta} ({test.bits}/{test.bytes})"
                return "none"
            print(f" {method} {first('bits')}, {first('bytes')}", end="")
        print()


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--review", action="store_true",
                        help="extra checks requiring the sibling exact.py and probes.py")
    if parser.parse_args().review:
        rounding_bounds()
        variance_witness()
        review_existing()
    else:
        small_checks()
        costs()
