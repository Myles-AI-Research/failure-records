"""Independent finite checks for the unknown-column-total formulas."""

from fractions import Fraction
from itertools import product, combinations, combinations_with_replacement
from math import comb, ceil


def compressed_first_row(x, k, eta):
    d, r = len(x), sum(x)
    m = min(k, r)
    top = sorted(range(d), key=lambda i: (-x[i], i))[:m]
    if sum(x[j] for j in top) < (1-eta)*r:
        return None
    b = min(d, 1//(32*eta))
    s = ceil(32*eta*m)
    blocks = [[] for _ in range(b)]
    for j in top:
        if len(blocks[j % b]) < s:
            blocks[j % b].append(j)
    ix = sorted(max(blocks, key=lambda t: sum(x[j] for j in t)))
    length = ceil(Fraction(d, b))
    assert 1 <= len(ix) <= s <= length
    if s > 1:
        assert length*m <= 3*d*s
    assert len({j % b for j in ix}) == 1
    mass = sum(x[j] for j in ix)
    assert mass >= 8*eta*r
    count = 8*len(ix)
    digits = [count*x[j]//mass for j in ix]
    # Any distinct recipients suffice after rounding down.
    for i in range(count-sum(digits)):
        digits[i] += 1
    assert sum(digits) == count and min(digits) >= 0
    err = sum(abs(Fraction(x[j], mass)-Fraction(z, count)) for j, z in zip(ix, digits))
    assert err <= Fraction(1, 8)
    return ix, digits


def blocked_subset():
    calls = active = positive = negative = collapsed = 0
    for dim in (2, 15, 65, 127, 255, 1025):
        for k in sorted({2, max(2, dim//2), dim}):
            for eta in (Fraction(1, 128), Fraction(1, 1024),
                        Fraction(1, 2049), Fraction(1, 2**17)):
                for weights in ((1, 2, 3, 4), (2,), (1000, 4, 3, 0), (1, 0, 0, 0)):
                    for support in sorted({1, k, dim}):
                        x = [weights[j % len(weights)] if j < support else 0 for j in range(dim)]
                        r = sum(x)
                        code = compressed_first_row(x, k, eta)
                        calls += 1
                        if code:
                            active += 1
                            ix, digits = code
                            collapsed += int(len(ix) > 1)
                        y = [0]*dim
                        y[-1] = r
                        for repair in ((dim-1,), tuple(range(min(k, dim-1)))):
                            for level in (1, 1-eta/2, 1-eta, 0):
                                gap = sum((x[j]-y[j])*level for j in repair)
                                decision = False if not code else (
                                    2 * sum(z*level for j, z in zip(ix, digits) if j in repair)
                                    > sum(digits))
                                if abs(gap) > (1-eta)*r:
                                    assert decision == (gap > 0)
                                    positive += int(gap > 0)
                                    negative += int(gap < 0)
    assert 0 < collapsed < active < calls and min(positive, negative)
    return calls, active, collapsed, positive, negative


def intersection_test():
    cases = 0
    for n in range(1, 6):
        for m in range(1, n+1):
            sets = list(map(set, combinations(range(n), m)))
            for size in range(1, len(sets)+1):
                for fam in combinations(sets, size):
                    b = min((len(a & c) for a, c in combinations(fam, 2)), default=m)
                    if b > 0:
                        assert size <= comb(n, m-b)
                        cases += 1
    return cases


def address_params():
    checked = wide = grouped = weighted = 0
    for kroot, r, p in product((2, 4, 32, 65, 128, 4096),
                               (1, 18, 4095, 8192, 65535, 2**30),
                               (0, 128, 255, 256, 512, 32768, 2**20)):
        k = kroot**2
        alpha = Fraction(1, p) if p else Fraction(0)
        u = min(r, kroot*p, p*p) if p else r
        w = Fraction(k, max(1, alpha**2*u**2))
        assert 1 <= w <= k and w*u >= k
        for d in (max(k, u), max(k, 2*u), max(k, 2**20*u)):
            m0 = max(1, u//4096)
            t = max(1, ceil(1024*alpha**2*m0**2))
            assert 1 <= t <= min(k, m0)
            count = t*(m0//t)
            bits = min(d//(2*count), k//t).bit_length()-1
            width = 1 << bits
            assert 2*count*width <= d and t*width <= k
            assert 2050*width >= min(Fraction(d, u), w)
            h = r//count
            assert (16*alpha*r)**2 <= t*h*h
            grouped += int(t > 1)
            wide += int(width > 1)
            weighted += int(1 < alpha*u and width > 1)
            checked += 1
    return checked, grouped, wide, weighted


def collision_variance():
    tested = 0
    for z in ((1, -1, 1), (0, -3, 2), (0, 0, -5)):
        for buckets in (1, 2, 3):
            for v in ((1, 1, 1), (0, 1, 1), (0, 0, 1), (1, Fraction(1, 3), 0)):
                mean = second = total = 0
                exact = sum(a*b for a, b in zip(z, v))
                for hashes in product(range(buckets), repeat=3):
                    for signs in product((1, -1), repeat=3):
                        bins = [0]*buckets
                        for i in range(3):
                            bins[hashes[i]] += z[i]*signs[i]
                        estimate = sum(v[i]*signs[i]*bins[hashes[i]] for i in range(3))
                        mean += estimate-exact
                        second += (estimate-exact)**2
                        total += 1
                cap = 2*sum(x*x for x in z)*sum(y*y for y in v)
                assert mean == 0 and second*buckets <= total*cap
                tested += total
    return tested


def ordered_pairs():
    checked = 0
    for messages in range(1, 5):
        width = comb(messages, messages//2)
        for d in range(2, 7):
            q, rem = divmod(d, width)
            served = d*d - width*q*q - (2*q+1)*rem if messages > 1 else d*d//4
            best = 0
            for sig in combinations_with_replacement(range(2**messages), d):
                count = sum((a & b) != a for a in sig for b in sig)
                best = max(best, count)
                checked += 1
            assert served == best
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Blocked subset (calls, active, multi, forced +, forced -):", blocked_subset())
    print("Intersecting set families:", intersection_test())
    print("Address parameters (total, groups, nontrivial bit, signed):", address_params())
    print("Signed bucket outcomes:", collision_variance())
    print("Singleton ordered-pair signature multisets:", ordered_pairs())

