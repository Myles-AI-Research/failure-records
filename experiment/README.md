# Choosing a date source after a parser upgrade

An agent must choose one of two sources before seeing a date string. Its old
parser handled ISO dates. When it gains a fallback parser, should it keep
using the same source? This experiment runs the parsing and fallback calls
on synthetic inputs with known distributions.

**The storage conclusion depends on what must be kept.** With 512 past
attempts per source and the margins already available, a 24-bit payload
lost 0.0546 percentage points on average against the historical table.
One query lost 5.2734 points. If the only purpose of the archive is to
choose a source, the margins can be omitted. A separate exact difference
code then used 13 bytes, less than the 16 bytes for the margins and the
24-bit payload together. All byte counts are lengths of serialized messages.

## Reproduce

From this directory, use CPython 3.13 and the standard library. The
reference run used CPython 3.13.17. These commands leave the records intact.

```sh
python -B checks.py
python -B run.py --smoke
python -B run.py
python -B audit.py
python -B gaps.py
python -B costs.py
```

The full run regenerates the histories, exercises the parsers and checks
all three deterministic output files. It took about half a minute here.
The audit takes a few more seconds and calculates the main results by a
second route. Timings vary. Only `--write` on `run.py` or `costs.py`
replaces the respective reference results.

## Design and scope

[PROTOCOL.md](PROTOCOL.md) gives the four populations and the comparison
plan fixed before the main run. No parameters were fit. Development used
toy examples and seeds below 100. Test seeds 100 through 131 each define
one paired history per population. Each source supplies 64 or 512
independent format draws, with the smaller log a prefix of the larger.
Dates use disjoint year ranges in the historical and deployment samples.
Results average the four populations equally. They describe these synthetic
tasks and do not measure model training or generalization to real logs.

[dates.py](dates.py) first tries Python's `date.fromisoformat`. On failure,
the observed state is a delimiter and the position of the four-digit year.
The six delimiters are slash, period, space, underscore, vertical bar and
colon. State IDs start at zero and alternate between year-month-day and
day-month-year within each delimiter. Failure labels are extracted from
the returned strings. The generator's format ID is hidden. The ordinary
workload has no ambiguous month order. The fallback splits a field,
constructs a calendar date, and passes only if it equals the expected date.

The historical log contains no enabled fallback. All frames in a history
are serialized before any query is generated. No codec gets the generator
weights, query, test responses or test seed as data. The sampler has a
separate pseudorandom stream. Its observations are in the frame. Decoding
uses no random seed. As in the decision problem, past successes are public.
Only their counts are used. Common raw successful strings, the agreed
schema, method, budget, exposure and incoming query are excluded from
message lengths. The comparison measures retained information after a
batch encoder has seen the logs. It places no streaming memory limit on
that encoder.

* The **binary census** tests every subset of at most three of 12 states,
  including the empty set. There are 299 queries per archive. Each fallback
  handles its designated formats with certainty.
* The **single draw** selects three formats once per population and seed.
  Each has an independent availability in {1/4, 1/2, 3/4}.
  The test executes all four equally likely availability slots.
  These fractional capabilities are
  disjoint from the binary census.
* The deployment evaluation runs each source on its 64-slot population,
  sharing the two potential outcomes across methods for a given query.
  The controller gets only the outcome for the action it chose, with no
  opportunity to switch or update. This is an exact evaluation of these
  finite deployment distributions. The historical sample still fluctuates.
  The timing run executes only the chosen source.

**Protocol clarification.** The original plan calls for a fresh query
per history. The implementation pairs the fractional query across the
two history lengths, because the query seed depends on population and
seed number alone. The 128 paired draws give 256 evaluations. Each
exposure uses 128 draws. Comparisons across lengths should preserve
these pairs. The original protocol and raw measurements are unchanged.

## Results

For each exposure there are 128 histories and 38,272 binary decisions.
Regret is the empirical score of the best source minus that of the chosen
source. A wrong choice counts only if that difference is positive.
Estimated ties go to source zero. Deployment success counts actual correct
dates, including successful retries. Here and below, pp means percentage
points. Values with ± give a mean and one standard error,
calculated across histories within each population and combined with equal
population weights. The 299 decisions sharing one history are dependent.

| Attempts per source | Method | Mean bytes | Binary regret (pp) | Binary success (%) | Single-draw success (%) |
| ---: | --- | ---: | ---: | ---: | ---: |
| 64 | Public margins | 8.00 | 4.1829 ± 0.1234 | 43.3043 | 35.6079 |
| 64 | Margins + 24-bit bins | 11.00 | 0.0614 ± 0.0048 | 47.6950 | 38.1165 |
| 64 | Exact table rank | 11.78 | 0 | 47.7439 | 38.0310 |
| 512 | Public margins | 13.00 | 4.5120 ± 0.0433 | 43.6250 | 36.3159 |
| 512 | Margins + 24-bit bins | 16.00 | 0.0546 ± 0.0053 | 48.3436 | 38.7268 |
| 512 | Exact table rank | 20.26 | 0 | 48.3892 | 38.8245 |

The population oracle scores 48.4061% on the binary census. The full
historical table falls short by 0.6623 pp at 64 attempts and 0.0169 pp
at 512. The additional paired deployment losses of the 24-bit bins are
0.0488 ± 0.0216 and 0.0456 ± 0.0093 pp respectively. A compressed choice
can sometimes fix a sampling error. At 64 attempts it improved 340 binary
decisions in population value and worsened 523. On the separate fractional
draws it gained 0.0854 ± 0.0774 pp at 64 attempts and lost 0.0977 ± 0.0476
pp at 512. These are descriptive comparisons on the paired draws.

**One archive for many queries.** At 512 attempts, 24-bit bins had
positive regret on 1,773 binary queries. Only 15 of 128 archives had zero
regret across the full census. With 64 attempts the corresponding counts
were 1,089 and 33. For a concrete failure, use population `shared`, seed
102, 512 attempts and binary query 179, covering states 2, 3 and 4.
The full table gives 257 versus 284 historical successes. The interval
rule tied and chose source zero, losing 27/512 on the historical table
and returning 30 correct dates instead of 38 on 64 deployment slots.

**Same 24-bit budget, different winners.** Mean binary regret at 512
attempts varies with where the differences between sources occur.

| Population | Bins (pp) | Exact frequent columns (pp) | Largest gaps (pp) | Within-column sample (pp) |
| --- | ---: | ---: | ---: | ---: |
| spread | 0.0173 | 3.0142 | 3.6061 | 0.5936 |
| shared | 0.0633 | 2.1033 | 1.7259 | 0.3325 |
| head | 0.1316 | 0.1010 | 0.1157 | 0.4994 |
| offset | 0.0060 | 0.0023 | 0.0027 | 0.6509 |

The uncorrected midpoint had the same measured 24-bit results as bins at
512 attempts. Its mean binary regret was 0.0758 pp at 64 attempts. At
64 attempts the 12-bit sign control had slightly better execution success
than the 12-bit bins (47.3950% versus 47.2960%) despite higher empirical
regret. There is no universal ranking.

## What fits in a message

[archive.py](archive.py) implements the original comparisons. Each public
frame carries two success counts and the combinatorial rank of the failure
column totals. Both parties know the row totals from the exposures and
success counts. A frame combines public and private bits before byte
rounding. The private budget is fixed, including any unused bits. At 64
attempts the fixed-margin exact rank already fits 24 bits in 8 of 128
histories and 36 bits in all of them. All capped methods switch to this
lossless code when it fits. At 512 attempts it never fits even 48 bits.

As context, the original failed strings alone average 945.08 and 7,579.69
ASCII bytes at the two sizes. The theoretical widths of indices retaining
their ordered state labels given the margins average 260.81 and 2,308.35
bits. These indices distinguish the permutations of the state multiset.
The experiment uses much stronger count-based baselines.

* `success` chooses by old successes alone. `margins` uses the full range
  of tables consistent with the public totals.
* `pairs` stores the first row in mixed radix using its feasible column
  ranges. `signed` stores all signed differences at fixed width in addition
  to the public data. `rank` enumerates feasible rows by suffix counts.
  `direct` encodes two row compositions with their success counts,
  omitting redundant column totals. It averages 11.85 and 20.01 bytes.
* `bins` starts with one bin per column. It increments the bin count of
  the widest range per bin whose increment fits the alphabet product.
  Each value maps to the floor of its zero-based offset times the bin
  count divided by the range size. `fixed` uses one common integer step,
  the smallest that fits. `midpoint` uses the same encoding as `bins`
  but ignores the row total after decoding the intervals.
* `columns` spends the budget on exact counts in descending order of public
  column frequency, skipping any that do not fit. `pairs_head` and
  `gap_head` select columns privately by largest cell or largest absolute
  difference. They pay for both the support and its values. The decoder
  uses the transmitted counts and allows all remaining feasible intervals.
  It does not infer further inequalities from the selection order.
* `sample` uses the bin alphabet sizes. An alphabet of size b transmits
  how many of b−1 uniformly drawn failures in that column came from source
  zero, without replacement. It expands each observed proportion, uses
  one half for unsampled columns, and distributes the row-total correction
  proportionally to column counts. `sign` uses one bit per column for a
  negative difference, deliberately leaving extra capacity unused.

Interval methods choose by the sign of the sum of the lowest and highest
possible score differences. Starting with the lower count in each column,
the decoder allocates the remaining row mass in ascending or descending
order of the capability to get those two endpoints. Scores use exact
integer arithmetic in quarter units. No floating-point tie tolerance is
needed.

### Additional control after seeing the first results

[gaps.py](gaps.py) tests a different storage contract. If only the action
is required, let D be the first failure row minus the second. At equal
exposures the comparison uses the sum of (v−1) times D. Its sign gives
the action without reading the original margins. This code cannot reconstruct
the original failure counts, absolute scores or audit trail.

| Attempts | Signs and magnitudes | Ranked differences | Physical bytes, either | Margins + 24-bit bins |
| ---: | ---: | ---: | ---: | ---: |
| 64 | 69 bits | 65 bits | 9 | 11 bytes |
| 512 | 104 bits | 101 bits | 13 | 16 bytes |

The first format uses 12 sign bits and a composition rank for the 12
magnitudes and the slack up to twice the exposure. The second groups
differences by the numbers of positive and negative positions. It ranks
these supports and the strictly increasing cumulative magnitudes on each
side, each bounded by the exposure. Both round-tripped all logged
differences. The resulting choices agreed with full replay, including ties,
in all 76,800 cases. These widths describe implemented representations.
No minimum cost for making the decision follows from this test. Keeping
the original public fields is still necessary when a separate task needs
them.

## Runtime and assumptions

[timings.csv](timings.csv) records a separate development workload with
`shared`, seed 5, 512 historical attempts per source and 24 private bits
for capped methods. [costs.py](costs.py) shuffles the method order, warms
up once and times seven rounds with one CPU process. The machine ran
Windows 11 on an Intel Core i9-13900HX with other work present. No GPU
or network service was used. Timings exclude generation of the fixture,
file I/O and the audit. They include parsing and counting 1,024 inputs,
serialization, decoding, 299 decisions, installing the corresponding tools
and 19,136 chosen-source executions with fallback calls. The success-only
baseline skips extracting old failure labels.

| Method | Bytes | Retry calls | Correct | Median total ms | Range ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct fixed-width table | 30 | 3,856 | 8,640 | 22.98 | 22.91–23.97 |
| Direct compressed rows | 20 | 3,856 | 8,640 | 23.28 | 22.89–24.72 |
| Signs and magnitudes | 13 | 3,856 | 8,640 | 23.19 | 22.88–23.65 |
| Exact table rank | 20 | 3,856 | 8,640 | 24.67 | 24.22–26.15 |
| Margins + 24-bit bins | 16 | 3,792 | 8,576 | 25.14 | 24.86–25.59 |

The capped implementation recomputes exact-rank fit on encode and decode.
It trades extra computation for an exact fallback when possible. There
is no demonstrated end-to-end speedup. Costs in a deployed environment
could differ substantially.

**When the visible format is insufficient.** Two source pairs in
[histories.json](histories.json) have one ISO success each in four attempts.
Among failures, source zero has three slash dates and source one has one
slash and two period dates. Only one slash date can be parsed as
day/month/year. The other three use month/day/year. The pooled rescue
probability is 1/4. The table forecasts 7/16 versus 5/16 in both cases.
Moving the only parseable slash date between sources changes realized
success from (2/4, 1/4) to (1/4, 2/4). Even the complete visible table
fails when recovery depends on the source after conditioning on the state.

## Evidence files

* [histories.json](histories.json) stores population and historical rows
  with ISO counts first, the fractional query, oracle totals and reversal
  inputs. Queries use pairs of quarter units and zero-based state IDs.
* [trials.csv](trials.csv) stores each byte string in hexadecimal.
  `emp4` sums four times the missing historical successes, `worst4`
  gives its per-query maximum, and `witness` gives the first maximizer
  in size then lexicographic order (−1 if none). The worst loss in pp
  is 100 × `worst4` / (4N). The mean uses 100 × `emp4` / (4N × 299). `better`
  and `worse` compare population values against the full historical
  decision. Binary `hits` and `retries` have denominator 299 × 64.
  Fields prefixed `draw_` refer to one fractional query with 256
  deployment slots.
* [summary.csv](summary.csv) gives per-population results for every
  budget. `sampling_pp` subtracts full-table deployment success from
  the population optimum. `gain_pp` compares the method with full
  replay, positive for a gain. `_se` uses 32 histories per group.
* [checks.py](checks.py) exercises 400 small ordered table pairs,
  interval decisions, frame truncation and parser behavior.
  [audit.py](audit.py) imports no simulator or codec. It checks frame
  widths, reconstructs historical counts from the recorded population
  and random stream, counts feasible tables by inclusion-exclusion, and
  recomputes decision metrics for bins, rank and margins. It relies on
  the recorded population and fractional query. It does not independently
  decode every baseline. [run.py](run.py) exercises all baseline decoders
  and compares execution with the population scores.

## Follow-up under a total byte budget

[EXTENSION.md](EXTENSION.md) documents another comparison designed after
the main run. It drops all success counts and column totals and reduces
the fixed exact record by one to three bytes. Use `python -B extension.py`
and `python -B extension_check.py` here to reproduce and audit it.
