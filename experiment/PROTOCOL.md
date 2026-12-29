# Frozen evaluation protocol

The target is a first choice between two hidden date sources after a new
fallback becomes available. It is an executable synthetic benchmark. The
controller receives an explicit description of the new capability. There
is no training of a language model and no claim about learning these skills.

## Before any evaluation

Development uses separate seed numbers below 100 and toy checks. No
configuration is selected for deployment on the basis of test scores.
All codecs see the same past observations and public totals. The encoder
can inspect all past failures before summarizing them. It receives no
query, generator parameters, source identities with external meaning,
test outcomes or test seed. The decoder receives only the agreed codec,
budget, schema and encoded message. Any random choices at encoding time
must be recoverable from the transmitted symbols or unnecessary for decoding.

Test 32 histories per condition, indexed 100 through 131, with 64 or 512
independent historical attempts per source. Within a seed, source names
and the 12 format identifiers are permuted. Histories at different sizes
use matched prefixes. Four synthetic populations stress different cases.
Entries count records in a 64-slot distribution, preceded by ISO successes.

| Population | Source A | Source B |
| --- | --- | --- |
| spread | 16, six 7s and six 1s | 16, six 1s and six 7s |
| shared | 16, 14, 14, five 4s and five 0s | 16, 14, 14, five 0s and five 4s |
| head | 16, 26, 2 and ten 2s | 16, 2, 26 and ten 2s |
| offset | 22, 12, 10 and ten 2s | 16, 2, 26 and ten 2s |

Both historical and future inputs are generated from these distributions.
Historical dates and deployment dates occupy disjoint years. The controller
commits to one source before fetching the raw string. No rerouting is allowed.
The old operation parses ISO dates. After the message is frozen, enable
some alternate format parsers. The retry uses only the string returned
by that source and succeeds only if it produces the correct calendar date.

## Comparisons

Use explicit encoders, byte strings and decoders. Count the public totals
separately from the extra pairing bits. Also compare storing both rows
directly, without paying separately for their implied column sums.
Compare the historical success rate and public margins alone with lossless
packed differences, packed pair counts, and ranking within the fixed margins.
At each extra budget of 12, 24, 36 and 48 bits, compare

- intervals obtained by quantizing public column ranges, using feasibility
  and both endpoints of the requested score difference,
- a fixed-width bin version and an estimate ignoring the row constraint,
- frequent public columns, frequent private pairs, large private differences,
- randomized within-column samples and a sign-only control.

Charge private choices of column identifiers. Precompute nothing from
test queries. If the exact rank fits, use it in every equal-budget method
and count the cost of checking. Also report how often this happens. Include
a simple direct full-table implementation in the cost comparison.

## Endpoints

1. On **all** 299 zero-one skills with support at most three, including
   the empty skill, report the mean and worst empirical regret for one
   reusable message per history. A tie has zero regret. Break estimated
   ties in favor of source zero.
2. Separately draw one fresh query per history after compression. Choose
   a uniformly random triple and independent capabilities in
   {1/4, 1/2, 3/4} on its members. These queries are disjoint from the
   binary census. Evaluate all four possible availability slots per
   deployment record with equal weight.
3. Compare deployment success, actual retry counts, missed gains versus
   the population oracle, and paired gains or losses versus replay of
   the full historical table. Execute on a census of the distribution
   for each source and query, with common outcomes across methods.
   This removes evaluation noise while retaining historical sampling
   error. Distinct queries on one history are not independent replicates.
4. Keep per-history measurements and failing examples. Compare complete
   parse, aggregation, encoding, decoding, decision and retry costs on a
   representative workload. No timing rank or speedup is a primary target.
5. Check a separate source-dependent reversal, with identical visible
   failure tables and pooled recovery rates. This is outside the model.

Stop the storage claim wherever an exact message is as cheap or cheaper.
Do not infer an operational benefit from empirical regret alone. The
observations cover only the given generators, sizes, codecs and skill sets.
