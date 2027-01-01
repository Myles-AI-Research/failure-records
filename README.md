# How Much Failure History Does a New Skill Need?

[简体中文](README.zh.md)

An agent chooses a source before it knows what date string it will get.
Both sources used to work equally often. One tended to fail on dates with
slashes, the other on dates with dots. The agent now has a parser for
slashes. Which source should it choose?

If the two failures swap places, the old success logs and all format
frequencies stay the same, but the right choice changes. This project
asks how many bits about those pairings must survive **before** the
upgrade is known.

[Read the preprint](manuscript/paper.pdf) · [Source](manuscript/paper.tex) ·
[Lean proof map](formal/README.md) · [Parser experiment](experiment/README.md) ·
[Total byte budgets](experiment/EXTENSION.md)

## Three findings

- **Decision cost can be smaller than table cost, or exactly as large.**
  For two actions with two successes in eight attempts each and four
  failure types occurring three times each, there are 44 possible tables.
  The shortest exact record for a single binary repair uses 14 messages.
  For up to two repairs it uses 20. Those are 6, 4 and 5 bits for the
  table and the two decision tasks. Six types seen once each with three
  failures per action require all 20 tables even for one repair.
- **The old success rates matter.** With two types and equal baselines,
  the sign of a single count difference suffices at equal exposure.
  With one extra success on one side, a later repair of unknown strength
  can require distinguishing every feasible table. The paper gives
  exact finite examples, a matching formula, and worst-case rates for
  sparse repairs. It separates a guarantee for every upgrade using one
  archive from a probability guarantee for a single fixed query.
- **Charge the whole record.** At 512 attempts per source, adding 24 bits
  to public totals cut mean historical regret from 4.5120 to 0.0546
  percentage points, but cost 16 bytes in total. Dropping the totals and
  ranking exact differences took 13 bytes with identical decisions to full
  replay. A 12-byte adaptive code was exact on these histories. A separate
  counterexample makes it fail. No end-to-end speedup was established.

The results concern an offline two-action decision under a supplied
rescue rule. The remedy preserves old successes, leaves the path to a
failure unchanged and works equally well on that type regardless of the
source. [A reversal](experiment/README.md#runtime-and-assumptions) shows
what fails otherwise. The environment executes real calendar operations
on synthetic strings. It does not train a model or test a deployed agent.

## Reproduce

Use CPython 3.13 (reference version 3.13.17), with assertions enabled.
The experiments and finite checks use only the standard library, one
process at a time, with no network, external datasets or GPU. From the
unpacked root, run either command.

```sh
python -B check.py --quick --verify
python -B check.py --verify
```

The first command checks the distribution against `SHA256SUMS` and
runs five small checks. The second runs all 23 checks, including the
first five. It regenerates deterministic trials in memory, compares
them with the recorded files, runs independent audits, and reports a
fresh timing sample. Expect a few minutes. Times depend on the machine
and load. The saved timing file is a historical measurement. Run without
`--verify` after making edits. Python checks do not invoke Lean or TeX.

- [Proofs](formal/README.md) use Lean 4.33.1 and a pinned Mathlib revision.
  They cover the exact singleton matching formula, a finite message lower
  bound, a deterministic binary encoding bound and other selected lemmas.
  The full asymptotic results still depend on written arguments, including
  the entropy bounds, randomness and the external sign-rank theorem.
- [Rebuild instructions](manuscript/BUILD.md) specify Tectonic, optional
  PDF checks and the pinned official JMLR style. Supply the original
  style file separately to rebuild. Reading the PDF needs no build tools.

## Try the finite solvers

```python
from exact import solve
from fractional import build

args = ((3, 3, 3, 3), (8, 8), (2, 2))
assert solve(*args, 1)["counts"] == 14
assert solve(*args, 2)["counts"] == 20
assert solve(*args, 2, "1/8")["counts"] == 8
assert build((8, 7), (8, 8), (1, 0), 1)["messages"] == 8
```

Arguments are column totals, attempt counts, old success counts, maximum
support and optional normalized tolerance. Use exact fractions or strings
at boundaries. A gap equal to the tolerance accepts either action. Small
exact searches can become exponential. The public data fix the query
order and codebook, which are excluded from incremental message length.

| Entry | Scope |
| --- | --- |
| [exact.py](exact.py) and [check_exact.py](check_exact.py) | Binary conflict coloring and an independent cover calculation. The response array uses actions 0 and 1. |
| [fractional.py](fractional.py) and [construct_fractional_check.py](construct_fractional_check.py) | Affine edge tests and an independent upper bound on conflict. The decoder returns action 0 or 1. |
| [construct_singleton.py](construct_singleton.py) | Matching and minimum vertex cover for the single binary repair. Returns +1 for the first action and −1 for the second. |
| [construct.py](construct.py) | Mixed radices, signed constraint certificates and pointwise public sampling, using count units and signed actions. |
| [probes.py](probes.py) and [endpoint.py](endpoint.py) | High-tolerance probes and the public-coin one-pair endpoint without column totals. |
| [blind.py](blind.py) and [codec notes](independent.md) | Standalone equal-row codecs, byte costs and cross-checks. |
| [lower_check.py](lower_check.py), [lower_blind_check.py](lower_blind_check.py), [unequal_check.py](unequal_check.py) | Finite tests of lower-bound witnesses, hidden supports and unequal success counts. |
| [Experiment files](experiment/README.md) | Frozen design, execution, byte frames, paired histories, costs and additional exploratory tests. |

The algorithms use different interfaces to expose their assumptions.
A theoretical alphabet size can differ from a serialized byte length,
and both omit the encoder's working memory and search. General existence
proofs for covers and private random tapes do not provide fast codecs.
The finite checks validate instances and specific computations. They do
not establish the rate theorems by sampling. AI assistants contributed
to this work, including proofs, code, writing and cross-checks.

## Distribution

**failure-records · v1.0.0** — Storage bounds and reproducible experiments
for choosing a first action after a skill upgrade.

Original Python and Lean code are under the [MIT License](LICENSE).
The preprint, original explanatory text and generated data are under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
[Third-party notices and attribution](NOTICE.md) explain exceptions.

