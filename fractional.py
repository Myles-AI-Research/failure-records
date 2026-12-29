"""Optimal small deterministic records for continuum-valued skills."""
from fractions import Fraction
from itertools import combinations, product
from math import prod
from exact import optimum, questions, tables


def build(c, n, s, k, epsilon=0):
    c, n, s = tuple(c), tuple(n), tuple(s)
    d = len(c)
    if len(n) != 2 or len(s) != 2 or any(type(x) is not int for x in (*n, *s, *c, k)):
        raise ValueError("two exposures and successes, integer data required")
    if not isinstance(epsilon, (str, Fraction, int)):
        raise TypeError("give a rational tolerance, e.g. '1/8'")
    epsilon = Fraction(epsilon)
    if min(n) <= 0 or any(a < 0 or a > b for a, b in zip(s, n)) or epsilon < 0:
        raise ValueError("invalid success counts, exposures or tolerance")
    if sum(n)-sum(s) != sum(c) or k < 0:
        raise ValueError("invalid public data")
    rows = tables(c, n[0]-s[0])
    coeff = [tuple(n[1]*a-n[0]*(b-a) for a, b in zip(x, c)) for x in rows]
    bias = n[1]*s[0]-n[0]*s[1]
    tol = prod(n)*epsilon
    vertices = questions(d, k)
    gaps = [[bias+sum(row[j] for j in v) for v in vertices] for row in coeff]
    adj = [0]*len(rows)
    witness = {}

    def separate(i, j):
        for L, T in enumerate(vertices):
            a, b = gaps[i][L], gaps[j][L]
            if min(a, -b) > tol or min(-a, b) > tol:
                return tuple(int(t in T) for t in range(d))
            if len(T) >= k:
                continue
            for t in range(d):
                u, v = coeff[i][t], coeff[j][t]
                if t in T or not u+v:
                    continue
                z = Fraction(-a-b, u+v)
                if 0 < z < 1 and abs(a+z*u) > tol:
                    return tuple(z if h == t else int(h in T) for h in range(d))
        return None

    for i, j in combinations(range(len(rows)), 2):
        v = separate(i, j)
        if v is not None:
            witness[i, j] = v
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    if d == 2:
        # The sorted tables form an interval order for this compatibility test.
        starts, enc = [0], []
        for i in range(len(rows)):
            if (adj[i] >> starts[-1]) & 1:
                starts.append(i)
            enc.append(len(starts)-1)
        count = len(starts)
        assert all(enc[i] != enc[j] for i, j in witness)
        assert all((i, j) in witness for i, j in combinations(starts, 2))
    else:
        count, enc, _ = optimum(adj)

    def decode(message, v):
        v = tuple(v)
        if len(v) != d or any(not isinstance(x, (Fraction, int)) or not 0 <= x <= 1 for x in v):
            raise ValueError("invalid skill")
        if sum(bool(x) for x in v) > k or message not in range(count):
            raise ValueError("invalid support or message")
        for code, a in zip(enc, coeff):
            if code == message and bias + sum(x*y for x, y in zip(v, a)) < -tol:
                return 1
        return 0

    return dict(encoder=dict(zip(rows, enc)), decoder=decode, messages=count,
                witnesses=witness, adjacency=adj)


def check():
    num = actions = 0
    for c in ((1, 1), (4, 3), (2, 3, 1), (1, 2, 2), (2, 1, 1, 2)):
        for r in range(1, sum(c)):
            s = (r % 3, (r+1) % 2)
            n = (r+s[0], sum(c)-r+s[1])
            for k, eps in product(range(1, len(c)+1), (Fraction(0), Fraction(1, 8))):
                sol = build(c, n, s, k, eps)
                assert sol["messages"] == optimum(sol["adjacency"])[0]
                if k == 1 and eps == 0 and s[0]*n[1] != s[1]*n[0]:
                    g = s[0]*n[1] - s[1]*n[0]
                    polarity = 1 if g > 0 else -1
                    labels = {tuple(max(abs(g), polarity*((v-a)*n[0] - a*n[1]))
                                    for v, a in zip(c, row)) for row in sol["encoder"]}
                    assert len(labels) == sol["messages"]
                num += 1
                sample = {v for v in product((0, Fraction(1, 2), 1), repeat=len(c))
                          if sum(map(bool, v)) <= k} | set(sol["witnesses"].values())

                for v in sample:
                    signed = []
                    for x, msg in sol["encoder"].items():
                        y = tuple(t-i for t, i in zip(c, x))
                        values = [Fraction(a+sum(u*b for u, b in zip(v, row)), m)
                                  for a, m, row in zip(s, n, (x, y))]
                        act = sol["decoder"](msg, v)
                        assert max(values) - values[act] <= eps
                        signed.append(values[0]-values[1])
                        actions += 1
                    for i, j in combinations(range(len(signed)), 2):
                        conflict = min(abs(signed[i]), abs(signed[j])) > eps and signed[i]*signed[j] < 0
                        if conflict:
                            assert (i, j) in sol["witnesses"]
                        if sol["witnesses"].get((i, j)) == v:
                            assert conflict
    for n in range(2, 20):
        for k in (1, 2):
            s = build((n, n-1), (n, n), (1, 0), k)
            assert s["messages"] == n
    print(f"{num} cases, {actions} decisions, 36 unequal-baseline examples")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    check()

