"""Independent checks of the pre-appendix finite assertions and reported data."""
from csv import DictReader
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from json import loads
from math import comb, sqrt, prod
from pathlib import Path
from statistics import mean, median, variance

ROOT = Path(__file__).resolve().parent / "experiment"


def matching(c, n, m, r, s, eps):
    # eps equals epsilon times n*m. The thresholds below are read off the draft.
    p = [1 + (eps + n*(m-s+z) - m*(n-r)) // (n+m) for z in c]
    q = [1 + (eps + m*(n-r+z) - n*(m-s)) // (n+m) for z in c]
    active = [j for j in range(len(c)) if p[j] <= min(r, c[j]) and q[j] <= min(s, c[j])]
    full, left, right = 0, [], []
    for bits in product((0, 1), repeat=len(active)):
        budget1 = sum(p[j] for j, b in zip(active, bits) if b) <= r
        budget2 = sum(q[j] for j, b in zip(active, bits) if not b) <= s
        support = {j for j, b in zip(active, bits) if b}
        if budget1 and budget2:
            full += 1
        elif budget1:
            left.append(support)
        elif budget2:
            right.append(support)
    adj = [[j for j, y in enumerate(right) if x < y and len(y)-len(x) == 1] for x in left]

    @lru_cache(None)
    def search(i, used):
        if i == len(left):
            return 0
        choices = [search(i+1, used)]
        for j in adj[i]:
            if not used >> j & 1:
                choices.append(1 + search(i+1, used | (1 << j)))
        return max(choices)
    return full, search(0, 0)


def exact_menu(gaps, eps):
    # Form permissible response vectors directly. No matching or threshold lemma.
    sign_rows = {
        tuple(1 if g > eps else -1 if g < -eps else 0 for g in row) for row in gaps
    }
    feasible = set()
    for row in sign_rows:
        alternatives = 0
        for pattern in range(2**len(row)):
            if all(not x or (x > 0) == bool(pattern >> j & 1) for j, x in enumerate(row)):
                alternatives |= 1 << pattern
        assert alternatives
        feasible.add(alternatives)
    todo = sorted([u for u in feasible if not any(v & u == v and v != u for v in feasible)],
                  key=int.bit_count)

    @lru_cache(None)
    def search(todo):
        if not todo:
            return 0
        avail = todo[0]
        best = len(todo)
        while avail:
            option = avail & -avail
            rest = tuple(u for u in todo if not u & option)
            best = min(best, 1 + search(rest))
            avail -= option
        return best
    return search(tuple(todo))


def partitions(total, size, maximum):
    if size == 1:
        if total <= maximum:
            yield (total,)
        return
    for first in range(min(total, maximum) + 1):
        for rest in partitions(total-first, size-1, first):
            yield (first, *rest)

def singleton_check():
    counts = fits = overlap = different = 0
    # Zeros in the margin allow smaller numbers of labels. Unordered columns suffice.
    for n in range(1, 5):
        for m in range(1, n+1):
            for r, s in product(range(n+1), range(m+1)):
                for c in partitions(r+s, 4, r+s):
                    margins = product(*(range(z+1) for z in c))
                    gaps = [tuple((n-r+x)*m - (m-s+z-x)*n for z, x in zip(c, row))
                            for row in margins if sum(row) == r]
                    assert gaps
                    thresholds = {0} | {abs(v) for row in gaps for v in row}
                    counts += 1
                    for eps in thresholds:
                        f, edges = matching(c, n, m, r, s, eps)
                        assert f + edges == exact_menu(gaps, eps)
                        fits += 1
                        overlap += f * edges > 0
                        different += m != n
    return counts, fits, overlap, different


def clipped_deficits():
    tests = conflicts = 0
    # Units are 1/(n*m). Positive baseline cases suffice by swapping rows.
    for n, m in product(range(1, 5), repeat=2):
        for r, s in product(range(n+1), range(m+1)):
            b = (n-r)*m - (m-s)*n
            if b < 0:
                continue
            for column in range(1, r+s+1):
                defects = sorted((column-i)*n-i*m for i in range(max(0, column-s), min(column, r)+1))
                for low, high in combinations(defects, 2):
                    for eps in range(n*m+1):
                        cuts = {Fraction(0), Fraction(1)}
                        cuts.update(Fraction(b+e, x) for x in (low, high) if x
                                    for e in (-eps, eps) if 0 < Fraction(b+e, x) < 1)
                        cuts = sorted(cuts)
                        samples = cuts + [(x+y)/2 for x, y in zip(cuts, cuts[1:])]
                        bad = any(b-t*low > eps and b-t*high < -eps for t in samples)
                        if b <= eps:
                            assert bad == (b-low > eps and b-high < -eps)
                        else:
                            assert bad == ((b-eps)*max(b-eps, high) > (b+eps)*max(b-eps, low))
                        tests += 1
                        conflicts += int(bad)
    for r in range(1, 129):
        a = [r+1-2*i for i in range(r+1)]
        assert len({(max(1, x), max(1, 1-x)) for x in a}) == r+1
        assert a[0] > 1 and a[-1] < 1
        assert all((x > 0 and x >= 1 and 1-x < 1) or (x <= 0 and 1-x >= 1) for x in a)
    return tests, conflicts


def archive_bits(n, d=12):
    magnitude = comb(2*n+d, d)
    count = sum(comb(d, p)*comb(d-p, q)*comb(n, p)*comb(n, q)
                for p in range(d+1) for q in range(d+1-p))
    return (count-1).bit_length(), d+(magnitude-1).bit_length()


def read_runs():
    with (ROOT/"trials.csv").open(encoding="utf-8", newline="") as src:
        return {(a["population"], int(a["seed"]), int(a["n"]), a["mode"], int(a["B"])): a
                for a in DictReader(src)}


def check_sizes():
    payload = loads((ROOT/"histories.json").read_text(encoding="utf-8"))
    hs = {(x["population"], x["seed"], x["n"]): x for x in payload["histories"]}
    assert len(hs) == 256
    rs = read_runs()
    pops = ("spread", "shared", "head", "offset")
    for a in pops:
        for seed in range(100, 132):
            lo, hi = (hs[a, seed, n] for n in (64, 512))
            assert lo["draw"] == hi["draw"]
            assert lo["weights"] == hi["weights"]
            assert all(x <= y for row, row2 in zip(lo["rows"], hi["rows"])
                       for x, y in zip(row, row2))

    def pooled(f):
        groups = [[f(pop, seed) for seed in range(100, 132)] for pop in pops]
        return mean(map(mean, groups)), sqrt(sum(map(variance, groups))/32)/4

    for n in (64, 512):
        def rate(a, i, name, item):
            return int(rs[a, i, n, name, 24 if name in ("bins", "columns") else 0][item])

        def emp(a, i, name):
            return 100 * rate(a, i, name, "emp4") / (4*n*299)

        def deploy(a, i, name):
            return 100 * rate(a, i, name, "hits") / (64*299)

        def draw(a, i, name):
            return 100 * rate(a, i, name, "draw_hits") / 256

        print("Width, tight and padded", n, archive_bits(n))
        for name in ("margins", "bins", "rank", "direct"):
            size = pooled(lambda a, i: rate(a, i, name, "bytes"))[0]
            print(name, f"{size:.4f}",
                  "%.4f +/- %.4f" % pooled(lambda a, i: emp(a, i, name)),
                  "%.4f" % pooled(lambda a, i: deploy(a, i, name))[0],
                  "%.4f" % pooled(lambda a, i: draw(a, i, name))[0])
        oracle = pooled(lambda a, i: 100 * hs[a, i, n]["oracle"] / (64*299))
        print("Oracle %.4f" % oracle[0])
        print("Binary loss %.4f +/- %.4f" %
              pooled(lambda a, i: deploy(a, i, "rank")-deploy(a, i, "bins")))
        print("Fractional gain %.4f +/- %.4f" %
              pooled(lambda a, i: draw(a, i, "bins")-draw(a, i, "rank")))
        print("Mistakes", sum(rate(a, i, "bins", "wrong") for a in pops for i in range(100, 132)))
        print("No mistakes", sum(not rate(a, i, "bins", "wrong")
                                 for a in pops for i in range(100, 132)))
        print("Rank fits 24,48:", [sum(h["payloads"]["rank"] <= bound
                                     for h in hs.values() if h["n"] == n) for bound in (24, 48)])
        for a in pops:
            print(a, ["%.4f" % mean(emp(a, i, name) for i in range(100, 132))
                      for name in ("bins", "columns")])
    with (ROOT/"timings.csv").open(encoding="utf-8", newline="") as src:
        rows = list(DictReader(src))
    for name in ("direct", "padded", "bins", "compact"):
        ts = [x for x in rows if x["mode"] == name]
        if ts:
            print(name, "%.2f" % median(int(x["total_ns"])/1e6 for x in ts),
                  {int(x["retries"]) for x in ts})
    skills = [s for j in range(4) for s in combinations(range(12), j)]
    assert skills[179] == (2, 3, 4)
    row = hs["shared", 102, 512]
    score = lambda u: u[0] + sum(u[j+1] for j in skills[179])
    assert list(map(score, row["rows"])) == [257, 284]
    assert list(map(score, row["weights"])) == [30, 38]
    return len(hs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Single state (margins, thresholds, mixed, unequal):", singleton_check())
    print("Histories checked:", check_sizes())
    print("Fractional boundary (tests, conflicts):", clipped_deficits())


