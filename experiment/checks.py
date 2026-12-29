"""Small, independent cross-checks for the bounded-message experiment."""

from collections import defaultdict
from itertools import product
from random import Random

from archive import (
    BOUNDED, EXACT, Totals, bits, composition, composition_index, decode,
    direct_encoding, encode, intervals, read_direct, read_side, solutions
)
from dates import (
    M, POPULATIONS, binary_skills, execute, fields, fresh_skill, history,
    observe, reversal, scores4, world
)


def tiny():
    # Generate both rows first, without the ranking DP or the archive code.
    n, m = 3, 3
    candidates = [a for a in product(range(n+1), repeat=m) if sum(a) <= n]
    buckets = defaultdict(list)
    for x, y in product(candidates, repeat=2):
        s = n-sum(x), n-sum(y)
        t = Totals(n, s, tuple(a+b for a, b in zip(x, y)))
        buckets[t].append(x)
        if composition(composition_index(x), sum(x), m) != x:
            raise AssertionError("composition mismatch")
        if read_direct(direct_encoding(t, x), n, m) != (s, x, y):
            raise AssertionError("direct frame mismatch")
    queries = [tuple(sorted((v, j) for j, v in enumerate(vs) if v))
               for vs in product((0, 1, 4), repeat=m)]
    for t, xs in buckets.items():
        if solutions(t)[0][t.r] != len(xs):
            raise AssertionError("wrong number of feasible tables")
        gaps = [[4*(t.s[0]-t.s[1]) + sum(v*(2*x[j]-t.c[j]) for v, j in q)
                 for x in xs] for q in queries]
        for i, x in enumerate(xs):
            for method in EXACT + ("margins",) + BOUNDED:
                for budget in ((0, 1, 2, 3) if method in BOUNDED else (0,)):
                    blob = encode(t, x, method, budget, Random(14))
                    tc, code = read_side(int.from_bytes(blob, "little"), n, m)
                    if t != tc:
                        raise AssertionError("wrong public data")
                    if method in BOUNDED and code >= 1 << budget:
                        raise AssertionError("exceeded budget")
                    plan = decode(blob, n, m, method, budget)
                    fallback = method in BOUNDED and bits(len(xs)) <= budget
                    if (method == "rank" or fallback) and code != i:
                        raise AssertionError("wrong lexicographic rank")
                    if method in EXACT or fallback:
                        feasible = [i]
                    elif method == "sample":
                        # A random estimate need not be an interval midpoint.
                        continue
                    else:
                        lo, hi = intervals(t, method, budget, code)
                        feasible = [k for k, y in enumerate(xs)
                                    if all(a <= b <= c for a, b, c in zip(lo, y, hi))]
                        if i not in feasible:
                            raise AssertionError("an interval excluded the truth")
                        if method == "midpoint":
                            continue
                    for q, ds in zip(queries, gaps):
                        values = [ds[k] for k in feasible]
                        if plan.choose(q) != int(min(values) + max(values) < 0):
                            raise AssertionError("wrong worst-case interval decision")
    return len(candidates)**2


def check_execution():
    for name in POPULATIONS:
        weights = world(name, 5)
        log = history(name, 5, weights, 32)
        _, rows = observe(log)
        for a, row in enumerate(weights):
            for q in binary_skills():
                if 4 * execute(fields(row), q)[0] != scores4(weights, q)[a]:
                    raise AssertionError("binary skill failed")
            q = fresh_skill(name, 5)
            if execute(log[a], q, range(4))[0] != scores4(rows, q)[a]:
                raise AssertionError("fractional skill failed")
    a, b = reversal()
    if a["actual_out_of_4"] == b["actual_out_of_4"]:
        raise AssertionError("reversal failed")
    # A malformed summary must fail instead of silently losing private bits.
    (t, x), _ = observe(log)
    blob = encode(t, x, "rank")
    try:
        decode(blob[:-1], t.n, M, "rank")
    except ValueError:
        pass
    else:
        raise AssertionError("truncated message accepted")


if __name__ == "__main__":
    print(f"Checked {tiny()} tiny ordered table pairs, including empty rows.")
    check_execution()
    print("Checked execution, source dependence and truncation.")
