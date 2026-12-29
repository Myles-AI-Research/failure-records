"""Exact replay of fixed-margin lower-bound witnesses. Standard library only."""

from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import ceil, comb, isqrt
from operator import xor

SIGNS = (1, -1)


def validate(rows, margins):
    assert sum(rows[0]) == sum(rows[1])
    assert all(min(c) >= 0 for c in zip(*rows))
    assert tuple(sum(c) for c in zip(*rows)) == margins


def gap(rows, query):
    assert all(0 <= x <= 1 for x in query)
    assert all(len(row) == len(query) for row in rows)
    a, b = (sum(c * v for c, v in zip(row, query)) for row in rows)
    return a - b


def small_comparison():
    count = 0
    for r, delta in ((17, 0), (37, 2), (69, Fraction(7, 4))):
        scale = int(delta) + 1
        maximum = r // (3 * scale)
        rem = r - 3 * scale * maximum
        margins = (2 * (scale * maximum + rem),) + (2 * scale * maximum,) * 2
        for i in range(maximum + 1):
            rows = ((scale * (maximum + i) + rem, 0, scale * (2 * maximum - i)),
                    (scale * (maximum - i) + rem, 2 * scale * maximum, scale * i))
            validate(rows, margins)
            for j in range(1, maximum + 1):
                query = (1, Fraction(2 * j - 1, 2 * maximum), 0)
                answer = gap(rows, query)
                assert answer == scale * (2 * i - 2 * j + 1)
                assert (answer > delta if i >= j else answer < -delta)
                count += 1
    # If the spacing is exactly the tolerance, strict separation is lost.
    assert gap(((1, 0, 2), (1, 2, 0)), (1, Fraction(1, 2), 0)) == -1
    return count


def threshold_witnesses(t=3, radix=5):
    # Tiny direct certificate before introducing asymptotic constants.
    scale, base, places = 8, 32, 2
    delta = Fraction(1, 2)
    peak = (base**places - 1) // (base - 1)
    assert t * peak < radix**t
    anchors = []
    for place in range(t):
        for digit in range(1, min(radix - 1, t * peak // radix**place) + 1):
            anchors.append(digit * radix**place)
    assert len(set(anchors)) == len(anchors)
    margins = (2 * scale * peak,) * (2 * t)
    margins += tuple(2 * scale * x for x in anchors for _ in SIGNS)
    positions = {a: 2 * (t + i) for i, a in enumerate(anchors)}
    table = {}
    for digits in product(SIGNS, repeat=t * places):
        values = [sum(base**j * digits[t*j+i] for j in range(places)) for i in range(t)]
        rows = []
        for side in SIGNS:
            row = [scale * (peak + side * y * z) for z in values for y in SIGNS]
            row += [2 * scale * a if side == y else 0 for a in anchors for y in SIGNS]
            rows.append(tuple(row))
        validate(rows, margins)
        table[digits] = rows

    def corrected(digits, level, selector):
        answer = [0] * len(margins)
        correction = 0
        for i, sign in enumerate(selector):
            if sign:
                answer[2*i + (sign == -1)] = 1
                for j in range(level + 1, places):
                    correction -= sign * base**j * digits[t*j+i]
        for place in range(t):
            digit = abs(correction) // radix**place % radix
            if digit:
                a = digit * radix**place
                answer[positions[a] + (correction < 0)] = 1
        assert sum(answer) <= 2 * t
        return tuple(answer)

    pairs = 0
    for a, b in combinations(table, 2):
        level = max(index // t for index, (x, y) in enumerate(zip(a, b)) if x != y)
        y = [a[i] if a[i] != b[i] else 0 for i in range(t*level, t*level+t)]
        query = corrected(a, level, y)
        assert query == corrected(b, level, y)
        assert gap(table[a], query) > delta and gap(table[b], query) < -delta
        pairs += 1

    tests = 0
    for x, rows in table.items():
        for level in range(places):
            total = 0
            for y in product(SIGNS, repeat=t):
                query = corrected(x, level, y)
                gap_x = gap(rows, query)
                raw = sum(y[i] * x[t*j+i] * base**j
                          for j in range(level+1) for i in range(t))
                assert gap_x == 2 * scale * raw
                z = sum(y[i]*x[t*level+i] for i in range(t))
                # Minimum possible E[Z g | Y] under the probability guarantee.
                total += (Fraction(abs(z), 3)
                          if z * gap_x > 0 and abs(gap_x) > delta else -abs(z))
                tests += 1
            assert total > 0 and 256 * total**2 > t * (2**t)**2
    return len(table), pairs, tests


def parameters():
    count = deep = 0
    for d in (4096, 8191, 1 << 18, 2**47, 2**95):
        for k in (2, 3, 39, 64, d//2, d):
            for r in (d//2, d, d * 2**22, d * 2**80):
                for delta in (0, 1, r // 1024, r // 128):
                    for single, binary in product((False, True), repeat=2):
                        if delta:
                            ratio = Fraction(r, delta)
                            T2 = (min(r*r, k*ratio**2, ratio**4) if single
                                  else min(r*r, (k*ratio)**2))
                        else:
                            T2 = r*r
                        D2 = min(d*d, T2)
                        m0 = isqrt(int(D2)) // 4096
                        if not m0:
                            continue
                        t = min(m0, k//2)
                        m = t * (m0//t)
                        radix = 1 + m//t
                        depth = (int(Fraction(T2, D2)).bit_length() - 1)//40
                        if binary:
                            # Exponents above 20*depth cannot tighten the cap.
                            cap = (radix**min(t, 20*depth)).bit_length() - 1
                            depth = min(depth, cap//20)
                        peak = (32**(depth+1)-1)//31
                        if single:
                            scale = 1 + isqrt(max(0, (64*delta**2-1)//t))
                        else:
                            scale = max(1, (3*delta + t-1)//t)
                        assert 4*m <= d and 6*scale*m*peak <= r and 2*t <= k
                        if binary and depth:
                            val = t * peak
                            assert (t >= val.bit_length() or val < radix**t)
                            size = charge = 0
                            step = 1
                            while step <= val:
                                top = min(radix-1, val//step)
                                charge += top*(top+1)*step//2
                                size += top
                                step *= radix
                            assert size <= m and charge <= 2*m*peak
                            deep += 1
                        count += 1
    assert deep
    return count, deep


def vectors(q):
    out = []
    seed_count = 1 << sum(comb(q, j) for j in range(4)).bit_length()
    for _ in range(q):
        avoid = {reduce(xor, s, 0) for j in range(4) for s in combinations(out, j)}
        out.append(next(i for i in range(seed_count) if i not in avoid))
    assert all(reduce(xor, s, 0) != 0 for j in range(1, 5) for s in combinations(out, j))
    return out, seed_count


def signed(seed, index):
    return 1 if (seed & index).bit_count() % 2 == 0 else -1


def sign(x):
    return 1 if x >= 0 else -1


def high():
    tables = seeds = queries = forced = 0
    for weights in ((255, 256, 257, 258), (1019, 5, 4, 3), (1, 1, 1024)):
        m = len(weights)
        r = sum(weights)
        margins = tuple(c for c in weights for _ in SIGNS)
        for x in product(SIGNS, repeat=m):
            rows = [[c if side*y == xi else 0
                     for c, xi in zip(weights, x) for y in SIGNS] for side in SIGNS]
            # Mix one token while keeping all public margins.
            if min(weights) > 1:
                for row in rows:
                    row[:2] = [max(row[:2])-1 if a else 1 for a in row[:2]]
            validate(rows, margins)
            tables += 1
            skills = list(product((0, 1), repeat=2*m))
            for side in SIGNS:
                for shrink in (Fraction(1, 1024), Fraction(1, 257)):
                    skills.append(tuple(1-shrink if side*y == xi else 0
                                        for xi in x for y in SIGNS))
            for h in (Fraction(1, 8), 1, 4, Fraction(r, 128)):
                u = Fraction(h*m, r)
                q = min(m, ceil((128*u)**2))
                ix = sorted(range(2*m), key=margins.__getitem__, reverse=True)[:q]
                n = sum(margins[j] for j in ix)
                b = ceil(Fraction(32*h, n)**2*q)
                assert 1 <= b <= q
                vec, count = vectors(q)
                candidates = []
                for seed in range(count):
                    flips = [signed(seed, j) for j in vec]
                    groups = [0]*b
                    for i, j in enumerate(ix):
                        groups[i % b] += flips[i]*margins[j]*sign(rows[0][j]-rows[1][j])
                    value = sum(map(abs, groups))
                    if value > 4*h:
                        candidates.append((value, seed, tuple(map(sign, groups))))
                seeds += count
                assert 12*len(candidates) >= count
                _, best, bits = max(candidates)
                for query in skills:
                    if sum(v > 0 for v in query) > m:
                        continue
                    queries += 1
                    result = gap(rows, query)
                    if abs(result) > r-h:
                        forced += 1
                        decoded = sum(bits[i % b]*signed(best, vec[i])*margins[j]*(2*query[j]-1)
                                      for i, j in enumerate(ix))
                        assert decoded * result > 0
    assert 3*11**13 < 12**13
    assert forced
    return tables, seeds, queries, forced


def uniform_witnesses():
    # Odd equal margins require a correction even when a prefix is zero.
    c = 531
    scale = 8
    rho = c % 2
    assert rho and c >= 2*scale*33+1
    scalar = multi = 0
    for high, low, orientation in product(SIGNS, repeat=3):
        z = 32*high + low
        for level, prefix in ((1, 0), (0, 32*high)):
            pair_diffs = [2*scale*z + rho, rho, rho + 64*scale, rho - 64*scale]
            rows = tuple(tuple((c + s*y*diff)//2 for diff in pair_diffs for y in SIGNS)
                         for s in SIGNS)
            validate(rows, (c,)*8)
            selected = [0]*8
            selected[orientation < 0] = 1
            j = pair_diffs.index(2*scale*prefix + rho)
            selected[2*j + (orientation > 0)] = 1
            assert gap(rows, selected) == 2*scale*orientation*(z-prefix)
            scalar += 1

    def double_pair(diff):
        left = c + diff//2
        out = []
        for target in (left, 2*c-left):
            out.extend((min(c, target), max(0, target-c)))
        return out

    for (z1, z2), signs in product(product((-33, -31, 31, 33), repeat=2),
                                  product(SIGNS, repeat=2)):
        correction = -32*(signs[0]*sign(z1)+signs[1]*sign(z2))
        bank = (z1, z2, 33, 33, 31)
        row = [cell for value in bank for cell in double_pair(2*scale*value)]
        rows = (row, [c-x for x in row])
        validate(rows, (c,)*len(row))
        query = [0]*len(row)

        def choose(i, direction):
            start = 4*i + 2*(direction < 0)
            query[start] = query[start+1] = 1

        choose(0, signs[0])
        choose(1, signs[1])
        if correction:
            assert abs(correction) == 64
            choose(2, sign(correction))
            choose(4, sign(correction))
        assert sum(query) <= 12
        assert gap(rows, query) == 2*scale*(z1*signs[0]+z2*signs[1]+correction)
        multi += 1

    forced = 0
    for k in (2, 3, 5):
        n = 2*k
        for x in product(SIGNS, repeat=n):
            row = tuple(int(a == b) for a in x for b in SIGNS)
            rows = (row, tuple(1-v for v in row))
            for omitted in range(n-k+1):
                chosen = range(omitted, omitted+k)
                query = [0]*(2*n)
                for i in chosen:
                    query[2*i+(x[i] < 0)] = 1
                assert gap(rows, query) == k
                assert gap(rows[::-1], query) == -k
                forced += 1
    return scalar, multi, forced


def edge_cases():
    # Pure columns and one neutral residual column if d is odd.
    cases = 0
    for d in range(3, 18):
        for k in range(2, d + 1):
            for c in (1, 2, 5, 18):
                if d*c % 2:
                    continue
                n = d//2
                selected = min(k, n)
                a = [c, 0]*n + [c//2]*(d % 2)
                rows = a, [c-x for x in a]
                validate(rows, (c,)*d)
                for e in (0, Fraction(selected, 3), Fraction(12*selected-1, 12)):
                    invisible = int((n-e)/4)
                    bad = max(0, selected - (n-invisible))
                    query = [0]*d
                    for i in range(selected):
                        query[2*i+(i < bad)] = 1
                    assert gap(rows, query) > c*e
                    assert gap(rows[::-1], query) < -c*e
                    cases += 1
                assert gap(rows, [1, 0]*selected+[0]*(d-2*selected)) == c*selected

    # The grouped branch uses at least two different orientation bits.
    q = 20
    vec, size = vectors(q)
    c = [128]*q
    r = sum(c)
    h = r//128
    b = ceil(Fraction(32*h, r)**2*q)
    assert b == 2
    hits = 0
    for seed in range(size):
        sums = [0]*b
        for i in range(q):
            sums[i % b] += c[i]*signed(seed, vec[i])*(1 if i < q//2 else -1)
        if sum(map(abs, sums)) > 4*h:
            hits += 1
    assert hits * 12 >= size
    return cases, hits, size



def finite_bridge():
    tested = grid = ceil_branch = 0
    for d in (65536, 2**18, 2**37, 2**67):
        for k in (2, 3, 4, 5, 6, 7, 31, 256, d//4, d):
            for r in (65536, d, d * 2**24, d * 2**100):
                for delta in (0, 1, r//8192, r//128):
                    top = min(r, Fraction(k*r, delta)) if delta else r
                    dim = min(d, top)
                    if dim < 65536:
                        continue
                    m = dim//4096
                    t = min((m+7)//8, max(1, (k+1)//4))
                    radix = 1 + m//t
                    root = isqrt(isqrt(int(top/dim)))
                    q = max(2, min(root, radix**min(t, root.bit_length())))
                    scale = 1 + delta//t
                    assert scale*t > delta and 8*(t-1) <= m
                    assert q <= radix**min(t, q.bit_length())
                    if k == 2:
                        cells = 2*m + 2*(2*q-1) + 1
                        cost = scale*(2*m*q + q*(2*q-1))
                        grid += 1
                    else:
                        assert 4*t-1 <= k
                        cells = 2*m + 2*(t*(radix-1) + 2*t) + 1
                        cost = scale*(2*m*q + radix*(q-1) + 2*t*q)
                    if t == (m+7)//8:
                        ceil_branch += 1
                    assert cells <= d and cost <= r
                    tested += 1
    return tested, grid, ceil_branch



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions.")
    print("Three-column comparisons:", small_comparison())
    print("Binary family (tables, separated pairs, signed tests):", threshold_witnesses())
    print("Parameter checks (total, with binary anchors):", parameters())
    print("High tolerance (tables, seeds, queries, forced):", high())
    print("Uniform margins (parity, paired, forced):", uniform_witnesses())
    print("Edge checks (margin cases, successes, seeds):", edge_cases())
    print("Finite packing (cases, grids, upper t branch):", finite_bridge())

