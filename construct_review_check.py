"""Integer and rational checks for the parameter calculations in the draft.

Run with assertions enabled. Only the standard library is needed. Tests use
scalar budgets and implicit powers so that some instances can be very large.
They do not prove the asymptotic statements.
"""
from fractions import Fraction
from math import comb, isqrt


def ceil_div(n, d):
    return (n + d - 1) // d


def ceil_root(n, d):
    s = isqrt(n // d)
    return s + int(s * s * d < n)


def scales():
    """Test adjacent floor and ceiling boundaries, including non-square k."""
    dims = [4095, 4096, 4097, 8191, 8192, 12288, 4096 * 19, 4096 * 20,
            4096 * 21, 4096 * (2**20 - 1), 2**32, 2**52]
    inverse_alphas = [0, 128, 129, 2**20 - 1, 2**20, 2**20 + 1,
                      2**32, 2**64, 2**128]
    counts = [0, 0, 0, 0]
    multi = [0, 0]
    largest = 0
    for d in dims:
        transition = 2 * (d // 4096)
        ks = {2, 3, 4, 9, 16, 25, 100, 625, d // 2, d - 1, d,
              transition - 1, transition, transition + 1}
        rows = [d - 1, d, d + 1, d * 2**20 - 1, d * 2**20, d * 2**20 + 1,
                d * 2**40, d * 2**80]
        for k in sorted(k for k in ks if 2 <= k <= d):
            for inv in inverse_alphas:  # zero denotes infinite R
                for r in rows:
                    for one in [False, True]:
                        t2 = r * r
                        if inv:
                            if one:
                                t2 = min(t2, k * inv**2, inv**4)
                            else:
                                t2 = min(t2, (k * inv)**2)
                        m0 = min(d, isqrt(t2)) // 4096
                        if m0 == 0:
                            continue
                        t = min(m0, k // 2)
                        m = t * (m0 // t)
                        b = 1 + m // t
                        assert (16384*m)**2 >= min(d*d, t2) >= (4096*m)**2
                        if t2 > d*d:
                            assert 8192*t >= k and 8192*k*b >= d
                        h = 1
                        if inv and one:
                            h = ceil_root(64*r*r, inv*inv*t)
                            assert h*h*inv*inv*t >= 64*r*r
                        elif inv:
                            h = ceil_div(3*r, inv*t)
                            assert 15*h*inv*t > 31*r
                        # L - 1 equals floor(log2(T^2/D_0^2)/40) before capping.
                        level = max(0, ((t2 // (d*d)).bit_length() - 1) // 40)
                        for binary in [False, True]:
                            ell = level
                            if binary and t < 20*level:
                                ell = min(ell, ((b**t).bit_length() - 1) // 20)
                            p = (32**(1 + ell) - 1) // 31
                            assert 6*h*m*p <= r
                            assert (31*p)**8 * d*d <= 32**8 * max(t2, d*d)
                            if ell and binary:
                                check_correction(t, p, b, h, m)
                            counts[2*int(binary) + int(one)] += 1
                            multi[int(binary)] += int(ell > 0)
                            largest = max(largest, 1 + ell)
    print("scale counts [fractional all, one, binary all, one]", counts)
    print("multi-scale counts [fractional, binary]", multi, "largest L", largest)


def check_correction(t, p, b, h, m):
    """Explicitly total the integer columns by digit and compare to the budget."""
    remaining = t*p
    units = pairs = positions = 0
    base = 1
    while remaining > 0:
        top = min(remaining, b - 1)
        units += base * top * (top + 1) // 2
        pairs += top
        base *= b
        remaining //= b
        positions += 1
    assert positions <= t and pairs <= m and base > t*p
    assert units <= b*t*p and 2*h*units <= 4*h*m*p


def constants():
    f = Fraction
    assert f(1, 27) > (f(4, 3) * (f(1, 16) + f(1, 31)) + f(1, 16))**2
    assert f(11, 12)**13 < f(1, 3)
    assert (192*3*4096)**4 < 128**3 * (31*4096 - 192)**4
    assert 192*(1 + 8*64) < 31*4096
    assert 192*10 < 31*4096 and 192*(1 + 8*2) < 31*4096
    print("rational constants OK")


def probes():
    f = Fraction

    def ceiling(x):
        return ceil_div(x.numerator, x.denominator)

    count = 0
    for m in [1, 2, 3, 4, 7, 8, 15, 16, 17, 127, 128, 129, 256, 1024, 10**6, 10**12]:
        for eta in [f(1, 128), f(1, 129), f(1, 2**20), f(1, 10**21), f(1, 128*m),
                    f(1, 128*isqrt(m)), f(1, 128*(isqrt(m) + 1)), f(1, 16*m + 128)]:
            q = min(m, ceiling((128*eta*m)**2))
            n = (1 - eta)*q/m  # lower bound on n/r
            b = ceiling((32*eta/n)**2 * q)
            assert 1 <= b <= q <= m and eta/n <= f(1, 127)
            assert (n - 2*eta)**2 * b > 16*eta**2 * 6*q
            q = ceiling(16*eta*m)
            assert 1 <= q <= m and 12*eta < (1 - eta)*q/m
            count += 1
    print("probes", count)


def finite():
    count = 0
    for base in range(2, 17):
        for p in range(1, 7):
            qs = list(range(2, min(base**p + 1, 11))) + [base**p - 1, base**p]
            for q in qs:
                if q < 2:
                    continue
                mass = sum(base**j * sum(range(1, min(base - 1, (q - 1)//base**j) + 1))
                           for j in range(p))
                assert mass <= base*(q - 1)
                assert 9**8*q*q <= (8*q)**7
                for a in [1, 7, 8, 9, 16, 17, 25, 64]:
                    t = a//8 + 1
                    vol = sum(comb(a, j)*(q - 1)**j for j in range(t))
                    assert vol**4 <= q**(3*a)
                    count += 1
    print("finite parameter tests, including repeats", count)


def blind_blocks():
    """Challenge the unknown-column construction with fractional queries.

    Maximize the rounded score under the necessary mass restriction on
    wrong-way query coefficients. This fractional knapsack includes zero
    counts and deliberately rounds the smallest weights up first.
    """
    from random import Random
    rng = Random(196)
    counts = [0, 0]
    for d in [3, 4, 7, 16, 31, 128, 511, 1024]:
        for m in sorted({1, d // 2, d - 1, d}):
            for q in [129, 255, 256, 257, 1024, 32*m + 128]:
                eta = Fraction(1, q)
                b = min(d, q // 32)
                s = ceil_div(32*m, q)
                largest = ceil_div(d, b)
                if s > 1:
                    assert s <= largest and largest*m <= 3*s*d
                active = rng.sample(range(d), m)
                for shape in range(4):
                    row = [0] * d
                    for i, j in enumerate(active):
                        row[j] = [1, m * int(i == 0), m - i, rng.randrange(1, 128)][shape]
                    r = sum(row)
                    assert r >= m
                    top = sorted(range(d), key=lambda i: -row[i])[:m]
                    blocks = [[] for _ in range(b)]
                    for i in top:
                        blocks[i*b//d].append(row[i])
                    selected = max((g[:s] for g in blocks), key=sum)
                    l = len(selected)
                    w = sum(selected)
                    assert 1 <= l <= min(largest, s) and w >= 8*r*eta
                    units = [8*l*x//w for x in selected]
                    deficit = 8*l - sum(units)
                    assert 0 <= deficit < l
                    for j in range(l - deficit, l):
                        units[j] += 1
                    assert sum(units) == 8*l
                    assert sum(abs(8*l*x - w*z) for x, z in zip(selected, units)) <= w*l
                    best = sum(z for x, z in zip(selected, units) if not x)
                    budget = eta*r
                    ratios = [(Fraction(z, x), x) for x, z in zip(selected, units) if x]
                    for ratio, x in sorted(ratios, reverse=True):
                        take = min(budget, x)
                        best += take*ratio
                        budget -= take
                    assert best <= 2*l
                    counts[int(s > 1)] += 1
    print("unknown-column blocks [s = 1, s > 1]", counts)


def archive():
    d = 12
    for n, expected in [(64, (65, 69)), (512, (101, 104))]:
        vectors = sum(comb(d, p)*comb(d - p, q)*comb(n, p)*comb(n, q)
                      for p in range(d + 1) for q in range(d + 1 - p))
        widths = (vectors - 1).bit_length(), d + (comb(2*n + d, d) - 1).bit_length()
        assert widths == expected
        print("archive", n, widths)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    scales()
    constants()
    probes()
    finite()
    blind_blocks()
    archive()

