"""Exact tests for the extension without public column counts."""

from fractions import Fraction as Q
from itertools import combinations, product


def paired(n, S, r):
    x, y = [0] * (2*n), [0] * (2*n)
    p = len(S)
    for i, j in enumerate(sorted(S)):
        x[2*j] = y[2*j+1] = r//p + int(i < r % p)
    return x, y


def gap(rows, query):
    x, y = rows
    return sum(x[j] - y[j] for j in query)


def supports():
    count = 0
    n, p, r = 9, 4, 17
    for left, right in combinations(map(set, combinations(range(n), p)), 2):
        for k, alpha in [(2, Q(1, 128)), (4, Q(1, 128)), (8, Q(1, 3)), (8, Q(127, 128))]:
            if alpha <= Q(1, 128):
                t = min(k//2, (p+1)//2)
                if len(left-right) < t:
                    continue
            else:
                if 2 * len(left & right) >= (1 - alpha)*p:
                    continue
                t = len(left-right)
            query = ([2*j for j in sorted(left-right)[:t]]
                     + [2*j+1 for j in sorted(right-left)[:t]])
            assert len(query) <= k and len(set(query)) == len(query)
            assert gap(paired(n, left, r), query) > alpha*r
            assert gap(paired(n, right, r), query) < -alpha*r
            count += 1
    return count


def addresses():
    count = 0
    m, t, B, r = 4, 2, 4, 15
    for hidden in product(range(B), repeat=m):
        x, y = [0] * (2*m*B), [0] * (2*m*B)
        h = r//m
        for i, a in enumerate(hidden):
            x[2*(i*B+a)] = y[2*(i*B+a)+1] = h
        x[0] += r % m
        y[0] += r % m
        assert sum(x) == sum(y) == r
        for first, bit in product(range(0, m, t), range(2)):
            for signs in product((0, 1), repeat=t):
                query = [2*(i*B+a) + (((a >> bit) & 1) ^ signs[i-first])
                         for i in range(first, first+t) for a in range(B)]
                target = sum(1 if ((hidden[i] >> bit) & 1) == signs[i-first] else -1
                             for i in range(first, first+t))
                assert len(query) == t*B
                assert gap((x, y), query) == h*target
                count += 1
    return count


def moments():
    # Check the variance estimate including reversed collision terms.
    count = 0
    d = 3
    for buckets in (1, 2, 3):
        for z in [(1, -1, 0), (0, 2, -3), (1, 1, 1)]:
            # Query weights are scaled by two to keep the loop integral.
            for v in product(range(3), repeat=d):
                target = sum(a*b for a, b in zip(z, v))
                total = square = trials = 0
                for j in product(range(buckets), repeat=d):
                    for sig in product((1, -1), repeat=d):
                        agg = [0] * buckets
                        for i in range(d):
                            agg[j[i]] += sig[i]*z[i]
                        val = sum(sig[i]*v[i]*agg[j[i]] for i in range(d))
                        total += val
                        square += (val-target)**2
                        trials += 1
                assert total == trials * target
                assert square*buckets <= (
                    trials * 2 * sum(a*a for a in z) * sum(b*b for b in v)
                )
                count += 1
    return count


def endpoint():
    best_by_d = []
    for d in range(2, 8):
        best = 0
        for code in product(range(4), repeat=d):
            a, b, c, f = (code.count(i) for i in range(4))
            served = sum((i & ~j) != 0 for i in code for j in code)
            assert 2*served == d*d - a*a - f*f - (b-c)**2
            best = max(best, served)
        assert (3*best >= 2*d*(d-1)) == (d <= 4)
        best_by_d.append(best)
    return best_by_d


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that checks are enabled.")
    print("PASS paired conflicts", supports())
    print("PASS address tests", addresses())
    print("PASS signed hash moments", moments())
    print("PASS maximum ordered pairs served by two messages, d=2..7", endpoint())

