"""Minimum fixed-length deterministic code for empty and binary singleton skills.

No external solver is needed. The combinatorial search is exponential in
the number of states with two potentially forced decisions. Positive labels
mean action one. Thresholds and all comparisons use exact arithmetic.
"""

from collections import deque
from fractions import Fraction


def vertex_cover(graph):
    """Maximum matching and minimum vertex cover of a bipartite graph.

    Left and right vertex names are disjoint. Breadth-first alternating
    paths avoid recursion. The final certificate uses no optimization solver.
    """
    left, right = {}, {}
    while True:
        seen = {u for u in graph if u not in left}
        queue = deque(sorted(seen))
        parent = {}
        end = None
        while queue and end is None:
            u = queue.popleft()
            for v in graph[u]:
                if v in parent or left.get(u) == v:
                    continue
                parent[v] = u
                if v not in right:
                    end = v
                    break
                w = right[v]
                if w not in seen:
                    seen.add(w)
                    queue.append(w)
        if end is None:
            cover = (set(graph) - seen) | set(parent)
            break
        while end is not None:
            u = parent[end]
            old = left.get(u)
            left[u] = end
            right[end] = u
            end = old
    if not (
        len(left) == len(right) == len(cover)
        and all(v in graph[u] and right[v] == u for u, v in left.items())
        and all(u in cover or v in cover for u in graph for v in graph[u])
    ):
        raise ArithmeticError("invalid matching/cover certificate")
    return left, cover


class Singleton:
    """Exact optimal protocol for fixed public columns, exposures and successes."""

    def __init__(self, C, exposures, successes, epsilon):
        N, M = exposures
        a, b = successes
        r, s = N - a, M - b
        self.C = tuple(C)
        tau = Fraction(epsilon) * N * M
        if (min(N, M) <= 0 or min(a, b, r, s) < 0 or tau < 0
                or any(not isinstance(c, int) or c < 0 for c in self.C)
                or sum(self.C) != r + s):
            raise ValueError("invalid margins or tolerance")
        self.r = r
        self.empty = 1 if a * M >= b * N else -1
        self.defaults = []
        self.active = []
        self.p, self.n = [], []
        for j, c in enumerate(self.C):
            p = (tau + N * (b + c) - M * a) // (M + N) + 1
            n = (tau + M * (a + c) - N * b) // (M + N) + 1
            may_a, may_b = p <= min(c, r), n <= min(c, s)
            self.defaults.append(-1 if may_b else 1)
            if may_a and may_b:
                self.active.append(j)
                self.p.append(p)
                self.n.append(n)
        self.index = {j: i for i, j in enumerate(self.active)}
        d = len(self.active)
        full, lower, upper = set(), set(), set()
        for mask in range(1 << d):
            ok_a = sum(v for i, v in enumerate(self.p) if mask >> i & 1) <= r
            ok_b = sum(v for i, v in enumerate(self.n) if not (mask >> i & 1)) <= s
            if ok_a and ok_b:
                full.add(mask)
            elif ok_a:
                lower.add(mask)
            elif ok_b:
                upper.add(mask)
        graph = {u: tuple(u | (1 << i) for i in range(d)
                          if not (u >> i & 1) and (u | (1 << i)) in upper)
                 for u in sorted(lower)}
        self.matching, self.cover = vertex_cover(graph)
        self.full = full
        self.labels = sorted(full | self.cover)
        self.count = len(self.labels)
        self.nbits = (self.count - 1).bit_length()

    def encode(self, x):
        if (sum(x) != self.r or len(x) != len(self.C)
                or any(not isinstance(v, int) or not 0 <= v <= c
                       for v, c in zip(x, self.C))):
            raise ValueError("invalid first row")
        need_a = need_b = 0
        for i, j in enumerate(self.active):
            if x[j] >= self.p[i]:
                need_a |= 1 << i
            if self.C[j] - x[j] >= self.n[i]:
                need_b |= 1 << i
        for rank, label in enumerate(self.labels):
            if need_a & label == need_a and not (need_b & label):
                return rank
        raise ArithmeticError("no valid message")

    def decide(self, rank, j):
        if not 0 <= rank < self.count:
            raise ValueError("rank outside alphabet")
        if j is None:
            return self.empty
        if not 0 <= j < len(self.C):
            raise ValueError("query outside alphabet")
        if j not in self.index:
            return self.defaults[j]
        return 1 if self.labels[rank] >> self.index[j] & 1 else -1

