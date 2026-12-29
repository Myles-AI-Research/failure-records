"""Synthetic histories and a real two-stage date normalization operation."""

from datetime import date
from itertools import combinations
from random import Random

from archive import Totals


SEPARATORS = "/. _|:"
M = 2 * len(SEPARATORS)
SLOTS = 64
POPULATIONS = {
    "spread": ((16,) + (7,)*6 + (1,)*6, (16,) + (1,)*6 + (7,)*6),
    "shared": ((16, 14, 14) + (4,)*5 + (0,)*5, (16, 14, 14) + (0,)*5 + (4,)*5),
    "head": ((16, 26, 2) + (2,)*10, (16, 2, 26) + (2,)*10),
    "offset": ((22, 12, 10) + (2,)*10, (16, 2, 26) + (2,)*10),
}


def render(expected, state, reverse=False):
    y, m, d = expected.isoformat().split("-")
    if state == -1:
        return expected.isoformat()
    if state % 2:
        parts = (m, d, y) if reverse else (d, m, y)
    else:
        parts = (y, m, d)
    return SEPARATORS[state // 2].join(parts)


def open_field(wire):
    try:
        return date.fromisoformat(wire), -1
    except ValueError:
        # Record the delimiter and year position, without normalizing the date.
        end = wire[4].isdigit()
        sep = wire[2] if end else wire[4]
        return None, SEPARATORS.index(sep) * 2 + int(end)


def install(skill):
    def parser(j):
        sep = SEPARATORS[j // 2]

        def convert(wire):
            fields = tuple(map(int, wire.split(sep)))
            try:
                return date(*reversed(fields)) if j % 2 else date(*fields)
            except ValueError:
                return None
        return convert

    return {j: (v, parser(j)) for v, j in skill}


def execute(panel, skill, slots=(0,)):
    """Run the controller's chosen source. Return correct dates and retry calls."""
    tools = install(skill)
    hits = retries = 0
    for wire, expected in panel:
        for slot in slots:
            result, j = open_field(wire)
            if j in tools and slot < tools[j][0]:
                retries += 1
                result = tools[j][1](wire)
            hits += result == expected
    return hits, retries


def observe(log):
    rows = []
    for fields in log:
        counts = [0] * (M + 1)
        for wire, expected in fields:
            result, j = open_field(wire)
            if j == -1 and result != expected:
                raise RuntimeError("invalid ISO label")
            counts[j+1] += 1
        rows.append(tuple(counts))
    a, b = rows
    n = sum(a)
    if n != sum(b):
        raise ValueError("unequal exposures")
    t = Totals(n, (a[0], b[0]), tuple(x+y for x, y in zip(a[1:], b[1:])))
    return (t, a[1:]), tuple(rows)


def world(name, seed):
    rng = Random(f"population/{name}/{seed}")
    states = list(range(1, M+1))
    rng.shuffle(states)
    rows = [(row[0],) + tuple(row[j] for j in states) for row in POPULATIONS[name]]
    rng.shuffle(rows)
    if any(sum(row) != SLOTS or len(row) != M+1 for row in rows):
        raise ValueError(name)
    return tuple(rows)


def fields(row, rng=None, n=None):
    population = [j-1 for j, count in enumerate(row) for _ in range(count)]
    if rng is None:
        year, indices = 2020, population
    else:
        year, indices = 1970, [rng.choice(population) for _ in range(n)]
    output = []
    for i, j in enumerate(indices):
        expected = date(year + i % 30, 1 + (i // 30) % 12, 13 + i % 16)
        output.append((render(expected, j), expected))
    return output


def history(name, seed, weights, n):
    return tuple(fields(row, Random(f"history/{name}/{seed}/{a}"), n)
                 for a, row in enumerate(weights))


def binary_skills():
    return tuple(tuple((4, j) for j in chosen)
                 for h in range(4) for chosen in combinations(range(M), h))


def fresh_skill(name, seed):
    rng = Random(f"query/{name}/{seed}")
    return tuple(sorted((rng.randint(1, 3), j) for j in rng.sample(range(M), 3)))


def scores4(rows, skill):
    return tuple(4 * row[0] + sum(v * row[j+1] for v, j in skill) for row in rows)


def reversal():
    """The same observed table and pooled rate can give opposite best sources."""
    day = date(2024, 3, 19)
    worlds = []
    for rescued_source in (0, 1):
        logs = []
        for source, states in enumerate(((-1, 1, 1, 1), (-1, 1, 3, 3))):
            logs.append([(render(day, j, reverse=j == 1 and
                                 (source != rescued_source or i != 1)), day)
                         for i, j in enumerate(states)])
        _, rows = observe(logs)
        hits = [execute(log, ((4, 1),))[0] for log in logs]
        predicted = scores4(rows, ((1, 1),))
        if tuple(hits) != ((2, 1) if rescued_source == 0 else (1, 2)):
            raise AssertionError("source dependence not detected")
        if predicted != (7, 5):
            raise AssertionError("different visible forecast")
        worlds.append(dict(inputs=[[s for s, _ in log] for log in logs], rows=rows,
                           pooled_prediction_out_of_16=predicted, actual_out_of_4=hits))
    if worlds[0]["rows"] != worlds[1]["rows"]:
        raise AssertionError("not observational twins")
    return worlds
