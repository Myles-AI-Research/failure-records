"""Post-protocol fixed-length codes, charged for the entire decision archive."""
import argparse
import csv
import io
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, sqrt
from statistics import fmean, variance
from pathlib import Path

from archive import bits, composition, composition_index
from dates import (M, SLOTS, POPULATIONS, fields, history, observe, world,
                   binary_skills, fresh_skill)
from gaps import compact, compact_width, read_compact, gap_plan
from run import measure, SIZES

ROOT = Path(__file__).resolve().parent
D = M + 1
RADIUS = Fraction(D**2//4, D)
METHODS = ("rows", "truncate", "balanced", "scales")


def rounded(a, n, h):
    """Largest remainders at denominator h. May include negative counts."""
    floor, remainder = zip(*(divmod(h*x, n) for x in a))
    assert sum(remainder) % n == 0
    up = set(sorted(range(len(a)), key=lambda j: -remainder[j])[:sum(remainder)//n])
    z = tuple(f + (j in up) for j, f in enumerate(floor))
    assert sum(z)*n == h*sum(a)
    return z


def difference(rows):
    return tuple(x-y for x, y in zip(*rows, strict=True))


def magnitude(z):
    return max(sum(max(0, a) for a in z), sum(max(0, -a) for a in z))


@cache
def capacity(mode, n, width):
    limit = width*8 - (2 if mode == "scales" else 0)
    def cost(h):
        if mode == "rows":
            return bits(comb(h+M, M)**2)
        return compact_width(h, M)
    return next(h for h in range(n, 0, -1) if cost(h) <= limit)


def denominators(c, n):
    h = c-int(RADIUS)
    if h < 1:
        raise ValueError("budget too small for this implementation")
    return h, min(n, 2*h), min(n, 4*h), n


def exact_caps(n):
    return n, n//2, n//4, n//8

def encode(rows, n, mode, width):
    a = difference(rows)
    if mode == "variable":
        tag, cap = max((j, c) for j, c in enumerate(exact_caps(n)) if magnitude(a[1:]) <= c)
        v = int.from_bytes(compact(a[1:], cap), "little")
        return (4*v + tag).to_bytes((2+compact_width(cap, M)+7)//8, "little")
    cap = capacity(mode, n, width)
    if mode == "rows":
        i, j = (composition_index(rounded(row, n, cap)) for row in rows)
        return (i*comb(cap+M, M) + j).to_bytes(width, "little")
    if mode == "truncate":
        z = tuple((1 if x >= 0 else -1) * (cap*abs(x)//n) for x in a[1:])
        return compact(z, cap).ljust(width, b"\0")
    if mode not in ("balanced", "scales"):
        raise ValueError(mode)
    levels = denominators(cap, n)
    for tag in (range(3, -1, -1) if mode == "scales" else (0,)):
        h = levels[tag]
        z = rounded(a, n, h)
        if magnitude(z[1:]) <= cap:
            value = int.from_bytes(compact(z[1:], cap), "little")
            if mode == "scales":
                value = 4*value + tag
            return value.to_bytes(width, "little")
    raise AssertionError("the guaranteed level did not fit")

def decode(data, n, mode, width):
    if width and len(data) != width:
        raise ValueError("wrong fixed length")
    value = int.from_bytes(data, "little")
    if mode == "variable":
        value, tag = divmod(value, 4)
        c = exact_caps(n)[tag]
        if len(data) != (2+compact_width(c, M)+7)//8:
            raise ValueError("wrong header or length")
        h = n
    else:
        c = capacity(mode, n, width)
        if mode == "rows":
            i, j = divmod(value, comb(c+M, M))
            z = difference((composition(i, c, D), composition(j, c, D)))
            return z, c
        elif mode == "scales":
            value, tag = divmod(value, 4)
            h = denominators(c, n)[tag]
        elif mode == "balanced":
            h = denominators(c, n)[0]
        elif mode == "truncate":
            h = c
        else:
            raise ValueError(mode)
    z = read_compact(value.to_bytes(len(data), "little"), c, M)
    return (-sum(z),) + z, h


def audit(rows, n, mode, z, h):
    a = difference(rows)
    if mode == "variable":
        assert a == z
        return Fraction(0)
    if mode == "rows":
        assert z == difference([rounded(r, n, h) for r in rows])
        bound = 2*RADIUS
    elif mode == "truncate":
        assert all(abs(n*b-h*x) < n and x*b >= 0 and n*abs(b) <= h*abs(x)
                   for x, b in zip(a[1:], z[1:], strict=True))
        bound = M
    else:
        assert z == rounded(a, n, h)
        bound = RADIUS
    assert sum(z) == 0
    assert magnitude([h*x-n*b for x, b in zip(a, z)]) <= n*bound
    return min(Fraction(1), Fraction(bound, h))

def trial(n, name, seed):
    weights = world(name, seed)
    _, rows = observe(history(name, seed, weights, n))
    ref = (compact_width(n, M)+7)//8
    methods = [(mode, ref-i) for i in range(1, 4) for mode in METHODS]
    frames = [(m, w, encode(rows, n, m, w)) for m, w in methods + [("variable", 0)]]
    panel = tuple(fields(r) for r in weights)
    census = measure(rows, weights, panel, binary_skills(), (0,))
    fractional, = measure(rows, weights, panel, (fresh_skill(name, seed),), range(4))
    for mode, width, data in frames:
        z, h = decode(data, n, mode, width)
        bound = audit(rows, n, mode, z, h)
        plan = gap_plan(z[1:])
        hits = calls = 0
        loss = []
        for skill, past, full, success, retries in census:
            a = plan.choose(skill)
            loss.append(past[full]-past[a])
            hits += success[a]
            calls += retries[a]
        skill, past, full, success, retries = fractional
        a = plan.choose(skill)
        single = past[full]-past[a]
        worst = max(loss)
        assert max(worst, single) <= bound * (4*n)
        yield dict(n=n, population=name, seed=seed, mode=mode, budget=width,
                   size=len(data), frame=data.hex(), h=h, bound=str(bound),
                   emp4=sum(loss), worst4=worst, witness=loss.index(worst) if worst else -1,
                   wrong=sum(e > 0 for e in loss), hits=hits, retries=calls,
                   draw_hits=success[a], draw_emp4=single, draw_retries=retries[a])

def summary(all_rows):
    print("N mode B avg_max_bytes exact_scale good wrong avg_pp se_pp max_pp binary% draw%")
    for key in dict.fromkeys((r["n"], r["mode"], r["budget"]) for r in all_rows):
        n, mode, width = key
        group = [r for r in all_rows if (r["n"], r["mode"], r["budget"]) == key]
        assert len(group) == 128
        mean = lambda f: fmean(r[f] for r in group)
        by_pop = [[r["emp4"] for r in group if r["population"] == name]
                  for name in POPULATIONS]
        se = sqrt(sum(variance(x)/len(x) for x in by_pop))/len(by_pop)
        k = 100/(4*n*len(binary_skills()))
        print(*key, f"{mean('size'):.3f}/{max(r['size'] for r in group)}",
              sum(r["h"] == n for r in group), sum(not r["wrong"] for r in group),
              sum(r["wrong"] for r in group), f"{k*mean('emp4'):.5f} {k*se:.5f}",
              f"{100*max(r['worst4'] for r in group)/(4*n):.4f}",
              f"{100*mean('hits')/(SLOTS*299):.5f} {100*mean('draw_hits')/(4*SLOTS):.5f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace reference measurements")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    # The 12-byte code happened to be exact on the finite evaluation.
    # Here is a two-source input outside that set where it is lossy.
    rows = ((0, 510, 2, 0, 0) + (0,)*8, (0, 0, 0, 511, 1) + (0,)*8)
    msg = encode(rows, 512, "scales", 12)
    z, h = decode(msg, 512, "scales", 12)
    assert h == 347 and z == (0, 346, 1, -346, -1) + (0,)*8
    assert gap_plan(z[1:]).choose(((4, 0), (4, 2))) == 0
    assert rows[0][1] + rows[0][3] + 1 == rows[1][1] + rows[1][3]
    out = [row for n, name, seed in product(SIZES, POPULATIONS, range(100,132))
           for row in trial(n, name, seed)]
    b = io.StringIO()
    writer = csv.DictWriter(b, out[0].keys(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(out)
    path = ROOT/"extension.csv"
    if args.write:
        path.write_bytes(b.getvalue().encode("utf-8"))
    assert path.read_text(encoding="utf-8") == b.getvalue(), "extension.csv differs"
    summary(out)


if __name__ == "__main__":
    main()

