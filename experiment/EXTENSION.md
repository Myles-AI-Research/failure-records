# Additional comparison under a total byte budget

This exploratory comparison was designed after the main results and the
exact difference check. It uses the same histories and queries. It is
not a second independent test set. No generator characteristics, new
skills or evaluations are passed to the encoder. Exposures, dictionary,
codec and target length are shared. Historical success counts and
column totals are omitted. Use the smallest whole-byte length of the
exact vector rank for the given exposure as a reference, then remove
one, two and three bytes. No per-query tuning is permitted.

Compare four fixed-width choices on every archive.

1. Round the two full distributions, each including the old success
   category, separately to the largest denominator fitting their two
   composition ranks.
2. Truncate the signed failure counts toward zero after scaling to
   the largest integer capacity fitting the difference rank.
3. Scale the signed difference of all counts including successes to
   a public denominator and round by largest remainders, keeping
   the sum zero. Drop the success digit and use the difference rank.
4. Do the same with four possible denominators and charge two bits for
   the choice. Start at the largest denominator guaranteed to fit by
   the error bound. Try that scale, double and quadruple (capped at
   the exposure), and the original scale. Save the finest fitting code.

Also report variable length for an exact rank. Use a two-bit header
selecting the smallest fitting capacity among N and its halves through
N/8. This measures an average and permits a longer worst case.
Evaluate empirical mistakes, maximum loss and mean binary regret and
report execution success on the binary census and fractional draw.
Use the same success definition and population weighting as in PROTOCOL.md.
Check each frame by decoding, including the width, and compare realized
regret against the relevant deterministic worst-case bound.


## How to reproduce and read the results

From this directory run `python -B extension.py` and
`python -B extension_check.py`. The first rebuilds the histories, executes
the calendar parsers and checks [extension.csv](extension.csv). The second
uses the [saved histories](histories.json) and byte strings, with no
imports from the simulator or the codecs. It reconstructs the ranks,
rounding, widths and metrics for 3,328 messages and 998,400 decisions.
Only the explicit `--write` option of the first script replaces the CSV.

The reference rank [gaps.py](gaps.py) accepts a signed vector whose
positive and negative masses are each at most its capacity. Four scales
reduce that capacity to make room for a two-bit index. For a given
byte budget, find the largest fitting integer capacity C up to N.
Include the success difference as a thirteenth entry. To round to
denominator h, multiply the zero-sum vector by h/N, take floors
(including on negative values), then round up in descending order of
the fractional parts until the sum returns to zero. Break ties by
increasing index, success first. Drop the success entry for storage.

If t entries round up, their fractional parts sum to at least t²/13.
The total excess is at most t(13−t)/13 ≤ 42/13 and equals the total deficit.
Thus the first denominator h = C−3 fits, and the empirical regret is
at most 42/(13h) in probability units. This argument uses the standard
[distribution rounding bound](https://www.reznik.org/papers/DCC11_quantization_of_distributions.pdf#page=5)
on a signed vector. The algorithm tries the larger denominators specified
above in descending order. Each frame stores its rank and any scale
index as an integer in little-endian order. The variable code uses the
low two bits for its capacity index, so the frame length can be read
without a separate delimiter.

The table gives the number of cases using the original scale and the
results for four scales. “Perfect” counts histories with no strictly
suboptimal binary decision. The regret columns are in percentage points
on the historical table. The final column is execution success on the
finite binary deployment census. The fractional query test uses the
same draw at both lengths for each population and seed.

| N | Bytes | Original scale | Perfect | Errors | Mean regret | Worst | Execution (%) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 8 | 128 | 128 | 0 | 0 | 0 | 47.74386 |
| 64 | 7 | 92 | 98 | 219 | 0.01127 | 4.6875 | 47.72868 |
| 64 | 6 | 13 | 35 | 882 | 0.04801 | 7.8125 | 47.73766 |
| 512 | 12 | 128 | 128 | 0 | 0 | 0 | 48.38924 |
| 512 | 11 | 82 | 99 | 54 | 0.00032 | 0.5859 | 48.38924 |
| 512 | 10 | 5 | 58 | 201 | 0.00134 | 0.9766 | 48.39055 |

In the last row, the code made 201 historically suboptimal choices.
Its choices, including any changes on ties, gave **32 more** correct dates across
2,449,408 execution slots compared with full historical replay. This
small difference on a fixed population does not establish improvement
on future data. The exact variable code averages 7.758 and 12.234 bytes,
with maxima of 9 and 13 bytes. The preprint's Table 3 reports all four
methods at the same byte budgets.

A critical case outside these histories has 512 failures on each side.
Pad (510, 2, 0, 0) and (0, 0, 511, 1) with eight zeros and enable repairs
on the first and third entries. With 12 bytes the four-scale code returns
a tie after rounding at 347. The true historical choice is the second
source by one success. The first script checks this counterexample.

## Evidence columns

In the CSV, `budget` is the total fixed length in bytes, zero for
variable length. `size` counts the stored bytes in `frame` (hex).
`h` is the denominator and `bound` the capped probability bound for the
given scale. The fields `emp4`, `worst4`, `witness`, `wrong`, `hits`,
`retries` and `draw_*` use the [main evidence conventions](README.md#evidence-files).
The command output reports standard errors from per-history regrets.
