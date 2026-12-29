"""Single-process scalar checks for the unequal public row budgets.

Use Python 3.10 or newer with assertions enabled. No project imports, optimizer,
random generator, floating-point tolerances, files or network are involved.
"""

from fractions import Fraction
from itertools import product
from math import ceil


def scalar_checks():
    nrows = queries = forced = unequal = caps = fixed = 0
    for n, d in product(range(1, 4), range(2, 4)):
        rows = [x for x in product(range(n+1), repeat=d) if sum(x) <= n]
        # Query weights and tolerances in half units to include exact ties.
        for x, y in product(rows, repeat=2):
            nrows += 1
            r, s = sum(x), sum(y)
            b = s-r
            c = [x[j]+y[j] for j in range(d)]
            a = [x[j]-y[j] for j in range(d)]
            for v in product(range(3), repeat=d):
                k = sum(t > 0 for t in v)
                m = min(n, k)
                z = [t-1 for t in v]
                score1 = 2*(n-r) + sum(X*t for X, t in zip(x, v))
                score2 = 2*(n-s) + sum(Y*t for Y, t in zip(y, v))
                gap = score1-score2
                assert gap == 2*b + sum(A*t for A, t in zip(a, v))
                assert gap == sum(A*(t-2) for A, t in zip(a, v))
                assert gap-b == sum(A*t for A, t in zip(a, z))
                assert -2*r <= gap <= 2*s
                if 1 not in v:
                    # The full binary support is identically tied.
                    if k == d:
                        assert gap == 0
                    else:
                        # Twice the signed normal, v - 2, differs from z = v - 1.
                        twice = sum(((d+1)*A-1)*(t-2) for A, t in zip(a, v))
                        assert twice == (d+1)*gap + 2*(d-k)
                        assert twice != 0 and (twice > 0) == (gap >= 0)
                        caps += 1
                for tol in range(2*n+1):
                    queries += 1
                    q = 1 + tol//(2*max(1, k))
                    lo = [(X//q)*q for X in x]
                    hi = [min(L+q-1, C) for L, C in zip(lo, c)]
                    estimate = 2*b + sum(t*(L+U-C) for t, L, U, C in zip(v, lo, hi, c))
                    assert abs(gap-estimate) <= 2*k*(q-1) <= tol
                    if k == 1 and 1 not in v and 2*c[v.index(2)] <= tol:
                        assert gap >= -tol if b >= 0 else gap <= tol
                    if abs(gap) <= tol:
                        continue
                    forced += 1
                    unequal += int(r != s)
                    sign = 1 if gap > 0 else -1
                    assert sign*estimate > 0
                    if min(2*r, 2*s) <= tol:
                        assert sign == (1 if 2*r <= tol else -1)
                        fixed += 1
                        continue
                    # Every remaining check uses integer-scaled count units.
                    assert abs(2*b) < 2*n-tol
                    loser = s if sign > 0 else r
                    loss2 = sum(X*(1-sign*t)+Y*(1+sign*t) for X, Y, t in zip(x, y, z))
                    assert loss2 == 2*loser-abs(gap) < 2*n-tol
                    assert sum(abs(A-sign*C*t) for A, C, t in zip(a, c, z)) <= loss2
                    assert sum(C-abs(A) for A, C in zip(a, c)) <= loss2
                    assert sum(sorted(c, reverse=True)[:m]) > tol-n
    return nrows, queries, forced, unequal, caps, fixed

def probe_checks():
    count = nonsingleton = large_b = capped = 0
    for m, denom in product((1, 2, 31, 128, 512, 8192, 65536, 2**25),
                            (128, 129, 255, 8192, 2**20, 2**31)):
        eta = Fraction(1, denom)
        q = ceil(16*eta*m)
        assert 1 <= q <= m
        h_over_n = eta*m / ((1-2*eta)*q)
        assert 4*h_over_n < Fraction(1, 3)
        q = min(m, ceil((128*eta*m)**2))
        h_over_n = eta*m / ((1-2*eta)*q)
        assert h_over_n <= Fraction(1, 126)
        b = ceil((32*h_over_n)**2*q)
        assert 1 <= b <= q <= m
        # (n-2h) * sqrt(b/(6q)) > 4h at the smallest possible n.
        assert (1-2*h_over_n)**2*b > 96*h_over_n**2*q
        assert b <= 1 + 1100*eta**2*m
        assert (1-Fraction(1, 12))**13 < Fraction(1, 3)
        count += 1
        nonsingleton += int(q > 1)
        large_b += int(b > 1)
        capped += int(q == m)
    return count, nonsingleton, large_b, capped


def digit_checks():
    cases = twostate = multigroup = tests = zero = 0
    for n, d in product((128, 129, 512, 65537, 2**25), (2, 3, 4, 127, 256, 1024, 16384)):
        for delta in sorted({Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1),
                             Fraction(5, 4), Fraction(n, 128), Fraction(n, 128)-Fraction(1, 8)}):
            t = Fraction(n)/max(1, delta)
            if t < 128:
                continue
            g = max(1, min(d, t)//128)
            h = 1 + (2*delta)//1
            q = n//(8*g*h)
            b = 2*h*q
            assert 2*g <= d and 256*g >= min(d, t) and 128*g <= t
            assert 2*delta < h <= 3*max(1, delta)
            assert q >= 5 and 48*g*q >= t
            assert (4*g+1)*h*q*8 <= 5*n
            cases += 1
            twostate += int(d == 2)
            multigroup += int(g > 1)
            zero += int(delta == 0)
            c = 4*h*q
            # The first row is fixed by the public total and each selected deficit.
            for shift in (0, q-1, q//2):
                digits = [shift if i % 2 == 0 else q-1-shift for i in range(g)]
                offsets = []
                for i, num in enumerate(digits):
                    u = 2*h*(q+num)
                    offsets.extend((u, b-u if i == 0 else -u))
                left = [(c-v)//2 for v in offsets]
                right = [(c+v)//2 for v in offsets]
                assert min(left+right) >= 0
                assert all(x+y == c for x, y in zip(left, right))
                assert sum(left) == (4*g-1)*h*q
                assert sum(right) == (4*g+1)*h*q
                assert (n-sum(left)) - (n-sum(right)) == b
                for i, num in enumerate(digits):
                    for j in {1, q-1, max(1, num), min(q-1, num+1)}:
                        weight = Fraction(2*q, 2*q+2*j-1)
                        score_x = n - sum(left) + weight*left[2*i]
                        score_y = n - sum(right) + weight*right[2*i]
                        assert Fraction(1, 2) < weight < 1
                        assert score_x-score_y == h*weight*(2*j-1-2*num)
                        assert abs(score_x-score_y) > delta
                        assert (score_x < score_y) == (num >= j)
                        tests += 1
    return cases, twostate, multigroup, zero, tests

def unequal_near_endpoint():
    forced = mixed = public = 0
    for n in (1024, 8192, 131072):
        h = n//128
        for length in (1, 4, 32, 256):
            for alpha, beta in ((0, 1), (h-1, 0), (1, h//2)):
                for a, b in ((alpha, beta), (beta, alpha)):
                    # Common tokens represent residual mixed columns.
                    for spill in (0, (h-max(a, b))//2):
                        r, s = n-a, n-b
                        def distribute(t):
                            return [t//length + int(i < t % length) for i in range(length)]
                        x = distribute(r-spill) + [0]*length + [spill]
                        y = [0]*length + distribute(s-spill) + [spill]
                        assert sum(x) == r and sum(y) == s and r != s
                        d = len(x)
                        c = [u+v for u, v in zip(x, y)]
                        top = sorted(range(d), key=lambda j: -c[j])
                        m = min(d, n)
                        for side in (1, -1):
                            for num in (n*2, n*2-1):
                                mask = [num if side*(u-v) > 0 else 0 for u, v in zip(x, y)]
                                gx, gy = sum(u*v for u, v in zip(x, mask)), sum(u*v for u, v in zip(y, mask))
                                gap = 2*n*(s-r)+gx-gy
                                assert side*gap > 2*n*(n-h)
                                err = sum(u*(n-side*(v-n))+w*(n+side*(v-n))
                                          for u, w, v in zip(x, y, mask))
                                assert err == 2*n*(s if side > 0 else r)-abs(gap) < 2*n*h
                                assert sum(c[j] for j in top[:m]) > n-2*h
                                mixed += int(spill > 0)
                                forced += 1
                                q = ceil(Fraction(16*h*m, n))
                                bad = sum(c[j] for j in top[:q] if
                                          ((x[j] >= y[j]) == (mask[j] >= n)) != (side > 0))
                                assert bad < 4*h and 3*bad < sum(c[j] for j in top[:q])
                                q = min(m, ceil(Fraction(128*h*m, n)**2))
                                p = [1 if x[j] >= y[j] else -1 for j in top[:q]]
                                cert = sum((x[j]-y[j])*p[i] for i, j in enumerate(top[:q]))
                                readout = sum(c[j]*(mask[j]-n)*p[i] for i, j in enumerate(top[:q]))
                                assert cert > 2*h and side*readout > 0
                                public += 1
    return forced, mixed, public


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Scalars (rows, queries, forced, unequal forced, cap signs, fixed):", scalar_checks())
    print("Probes (cases, q>1, b>1, q=m):", probe_checks())
    print("Digits (cases, d=2, multiple pairs, zero tolerance, thresholds):", digit_checks())
    print("High tolerance (forced, mixed, certificates):", unequal_near_endpoint())




