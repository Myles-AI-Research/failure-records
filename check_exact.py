"""Independent finite checks via subsets of row tokens and response covers."""
from functools import lru_cache
from itertools import combinations
from fractions import Fraction
import exact


def maximal(parts):
    kept = []
    for p in sorted(set(parts), key=int.bit_count, reverse=True):
        if p and all(p & a != p for a in kept):
            kept.append(p)
    return kept


def cover_size(gaps, eps):
    # A partial response vector covers a subset of histories.
    # Any dominated subset stays dominated after a common extension.
    full = (1 << len(gaps)) - 1
    family = [full]
    for column in zip(*gaps):
        legal = [sum(1 << i for i, gap in enumerate(column) if sig*gap >= -eps)
                 for sig in (-1, 1)]
        if full not in legal:
            family = maximal(mask & a for mask in family for a in legal)
    choices = [[a for a in family if (a >> i) & 1] for i in range(len(gaps))]

    @lru_cache(None)
    def possible(uncovered, left):
        if uncovered == 0:
            return True
        if not left or max((a & uncovered).bit_count() for a in family)*left < uncovered.bit_count():
            return False
        j = min((i for i in range(len(gaps)) if (uncovered >> i) & 1),
                key=lambda i: len(choices[i]))
        return any(possible(uncovered & ~a, left-1) for a in choices[j])

    return next(k for k in range(1, len(gaps)+1) if possible(full, k))


def independent(case):
    c, n, s, k = [case[f] for f in ("columns", "exposures", "successes", "k")]
    tokens = [j for j, size in enumerate(c) for _ in range(size)]
    qs = [tuple(j for j in range(len(c)) if mask >> j & 1)
          for mask in range(1 << len(c)) if mask.bit_count() <= k]
    pairs = {}
    for left in combinations(range(len(tokens)), n[0]-s[0]):
        row_a = [tokens[i] for i in left]
        x = tuple(row_a.count(j) for j in range(len(c)))
        if x in pairs:
            continue
        row_b = [j for i, j in enumerate(tokens) if i not in left]
        assert len(row_b) + s[1] == n[1]
        pairs[x] = [Fraction(s[0]+sum(j in q for j in row_a), n[0]) -
                    Fraction(s[1]+sum(j in q for j in row_b), n[1]) for q in qs]
    assert len(pairs) == case["tables"]
    change_points = sorted({abs(g) for row in pairs.values() for g in row} | {Fraction(0)})
    front = []
    calls = 0
    for eps in change_points:
        m = cover_size(list(pairs.values()), eps)
        a = exact.solve(c, n, s, k, eps)
        assert set(a["tables"]) == set(pairs)
        assert set(a["skills"]) == set(qs) and m == a["counts"]
        if not front or front[-1][1] != m:
            front.append((str(eps), m))
        for row, code in zip(a["tables"], a["encoder"], strict=True):
            for q, action in zip(a["skills"], a["decoder"][code], strict=True):
                gap = pairs[row][qs.index(q)]
                assert action in (0, 1) and (gap if action else -gap) <= eps
                calls += 1
    assert front == [(p["regret"], p["messages"]) for p in case["frontier"]]
    return len(change_points), calls


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    results = [independent(c) for c in exact.examples()]
    for args in [((1, 1, 1), (2,)*3, (1,)*3, 1),
                 ((1, 1), (2, 2), (1,), 1),
                 ((1, 1), (3, 3), (2, 2), 1, 1/3)]:
        try:
            exact.solve(*args)
        except (TypeError, ValueError):
            continue
        raise AssertionError("invalid input accepted")
    assert exact.solve((1, 1), (3, 3), (2, 2), 1, "1/3")["counts"] == 1
    assert exact.solve((1,1), (2,2), (1,1), 1, Fraction(1,2))["counts"] == 1
    assert exact.solve((1,1), (2,2), (1,1), 1, Fraction(499,1000))["counts"] == 2
    print(f"{len(results)} cases, {sum(a for a,b in results)} exact cover problems, "
          f"{sum(b for a,b in results)} decoded actions checked")
