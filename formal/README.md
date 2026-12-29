# Lean proof map

[Proofs.lean](Proofs.lean) includes the exact singleton message theorem,
the finite packing proposition, and selected steps of the rate proofs.
[Quantize.lean](Quantize.lean) verifies a deterministic binary codec.
Each file is self-contained apart from its imports. All names below
are in the namespace `FailureRecords`.

## Recheck the two files

The reference versions are Lean 4.33.1 (commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The first file imports
specific Mathlib modules. The second imports only `Std`. In a POSIX shell,
set `MATHLIB_ROOT` to a Lake project with this Mathlib revision and its
dependencies already built. Start in the root of this release.

```sh
FORMAL="$PWD/formal"
cd "$MATHLIB_ROOT"
lake env lean --version
lake env lean -j1 "$FORMAL/Proofs.lean"
lake env lean -j1 "$FORMAL/Quantize.lean"
```

The original checks supplied prebuilt modules via `LEAN_PATH` and ran
`lean -j1` directly. With Lean 4.33.1 selected, `lean -j1 "$FORMAL/Quantize.lean"` also
works on its own. Both checks should exit successfully. Each
`#print axioms` report should list at most `propext`, `Classical.choice`
and `Quot.sound`. The checks use the Lean kernel and the imported
libraries. They require no experimental data or external proof certificates.
The embedded `fail_if_success` tests check particular rejected terms,
including a one-way implication offered for an equivalence and a bound
weakened by one. These tests check the statement interfaces. They give
no independent proof of the model's empirical assumptions.

## Decision criterion

`acceptedDecision : DecisionClaim` quantifies over arbitrary real scores,
input and query types, a nonnegative tolerance ε and an encoder. A
two-action decoder can meet the loss guarantee exactly when no two
inputs with the same message force opposite answers to a common query.
The comparisons in `Conflict` are strict. `boundary` checks equality.
`three_actions` exhibits three tables with the same margins. Every pair
shares an optimal response to each singleton query, yet no response
works for all three. This limits the pairwise criterion to two actions.

## Exact singleton cost

`Prescription.acceptedAlphabet : Prescription.AlphabetClaim` takes finite
failure types, public natural success counts s₁, s₂, failure totals r₁,
r₂ and column totals C with ∑ C = r₁ + r₂. Both exposures Nᵢ = sᵢ + rᵢ
must be positive and ε must be nonnegative. A message is chosen for each
valid pair of rows **before** the query. The same message must answer
every singleton. The empty intervention has a public optimal response.

A finite alphabet M suffices for binary singleton queries exactly when

```text
|F| + maximum matching size ≤ |M|.
```

The same equivalence holds for repair strengths in [0,1] if the baseline
rates s₁/N₁ and s₂/N₂ differ by at most ε. Taking M to be `Fin (2 ^ b)`
gives the fixed-length bit test. `Prescription.precommit` turns the quantifiers
`∀ table, ∃ message, ∀ query` into a single encoder by classical choice.
`Prescription.acceptedBits` states the bit test for the score and
encoder-decoder format of `DecisionClaim`. No bound on the time needed
to find these messages is implied.

* `Prescription.forced` derives each threshold from the two normalized
  scores. The code uses the least **nonnegative** integer strictly above
  the crossing point. This clips floor-plus-one at zero and preserves the
  comparison with every count. The active indices U have both thresholds
  within the corresponding row and column budgets. On U both are positive,
  since `incompatible` shows their sum exceeds the column total.
* `budgets` in the same namespace realizes any disjoint demands exactly
  when the two sums of required counts fit the respective rows. The proof
  fills integer intervals on the entire table, including inactive columns.
  `one_free`, `two_labels` and `reduction` show that a maximal feasible
  prescription leaves at most one active column open.
* A label H is the subset of U answered by action 1. Test the first demand
  on H and the second on U minus H. Labels passing both tests form F.
  Connect a label passing only the first test to any label passing only
  the second obtained by adding one index. `singleton_graph` proves that
  all feasible tables are served precisely by menus containing F and
  meeting every edge.
* `Singleton.exact_cover` proves the matching formula for any such
  bipartite graph. `Prescription.acceptedSingleton` recovers a decoder
  and a sharp lower bound on every competing finite alphabet.
  `Prescription.fractional_iff` proves the fractional extension by
  affine interpolation, even allowing a decoder to inspect the strength.

## Unequal baseline rates

At zero tolerance, suppose the score gap is g − u dⱼ for a repair
of strength u in [0,1] at j, with common g > 0. `Clip.acceptedClip`
characterizes a valid encoder by equality of the vectors
(max(g,dⱼ))ⱼ within each message. `Clip.messages` proves the alphabet
must admit an injection from the set of realized vectors and conversely.
`Clip.data` proves the affine score identity for the actual counts.
`Clip.actual` instantiates the alphabet criterion on admissible tables.

`Contrast.acceptedContrast` checks two columns of totals (r+1,r),
successes (1,0) and exposures (r+1,r+1). The possible first rows are
(i,r−i) for 0 ≤ i ≤ r. For r ≥ 1 and 0 ≤ ε < 1/(r(r+1)), two messages
suffice for binary repairs and `Contrast.binary_lower` shows both are
necessary. Fractional singleton repairs need exactly r+1 messages.
For i < j, `Contrast.distinguish` chooses the first column if 2i < r
and the second otherwise, then finds a strength forcing opposite answers.

## Fixed public margins and simultaneous lower bounds

Here the rows have common failure count r, common success count s and
positive exposure N = s + r. Each query rescues exactly a subset of at
most k states. `Solves` requires the same encoder and decoder to work for
all tables with the prescribed margins. The decoder receives a message in
`Fin (2 ^ b)` and the query. The score in `value` is the success count
plus rescued failures, divided by N.

In `acceptedFinite : FiniteClaim`, m denotes the word length, B the
integer base, and b the number of bits. Assume B and t are positive and
all counts are nonnegative integers, with

```text
2 ≤ q ≤ B^p
8(t−1) ≤ m
3t+p−1 ≤ k
2hmq + h[B(q−1)+2tq] ≤ r
0 ≤ ε,  εN < ht.
```

For some feasible common public margins on at most
`2m + 2[p(B−1)+2t] + 1` states, every deterministic scheme satisfies
`q^m ≤ 2^(4b)`. This is a worst-case choice of public margins.
Other margins can permit much shorter messages.

| Result | What it proves |
|---|---|
| `margins`, `state_count` | One pair of states per variable and per anchor, plus a padding state. Margins are independent of the word. |
| `orient_many`, `query`, `separation` | Choose t differences, orient their signs, and cancel the midpoint with anchors. Its magnitude is below 2tq in units of h. The same query forces opposite answers with gaps at least ht/N. |
| `acceptedPacking : PackingClaim` | If all integers below 2tq are representable in at most u anchor picks, k ≥ t+u and εN < ht, every code of minimum Hamming distance t injects into the messages. |
| `Bank.radix` | A truncated base-B construction covers the remainders in p picks. There are 2t coarse anchors of weight q, of which at most 2t−1 are used. Both the stated mass and state budgets include the spare anchor. |
| `grid` | Support two distinguishes all q^m words if εN < h, using weights from 1 to 2q−1 for a single threshold pick. |
| `weighted_code`, `acceptedCount : CountClaim`, `rate` | A maximal code covers all words. Weighting each matching coordinate by an integer L ≥ 1 gives `q^m L^max(0,m+1−t) ≤ 2^b (L+q−1)^m`. Choosing L = 8q gives the finite result above. |
| `pure_margins`, `pure_conflict`, `singleton` | In the binary orientation cube, mismatching pairs of total weight above εN give a separating query. When each pair exceeds εN individually, even singleton queries require at least one bit per pair. |
| `public_packing` | On a finite uniform public tape, if each word is served on at least G tapes, then the number of words times G is at most the number of tapes times 2^b. Each successful input and tape pair must answer every allowed query. |

## Decoder and comparison lemmas

* `Quantize.quantize` gives a single encoder and decoder for public
  column totals C and positive integer widths qᵢ. The rows have equal
  failure totals r ≤ N and equal positive exposures N. The message
  alphabet has size ∏ᵢ (⌊Cᵢ/qᵢ⌋+1). The integer loss is at most the
  smaller sum of qᵢ−1 over a binary query and over its complement.
  `Quantize.sparse` gives `min(k,⌊d/2⌋)(Q−1)` for common width Q and
  support at most k. Divide by N for normalized regret. The proof uses the untrimmed
  width of each bin and chooses between the direct and complement tests.
  Tighter row-aware intervals in the software are checked separately.
* `Probe.accepted : Probe.ProbeClaim` and `Probe.grouped` use two
  nonnegative real rows p,n of common mass r. For τ ≤ r, any vector y
  with |yᵢ| ≤ 1 and ⟨y,p−n⟩ > 2τ gives loss at most r−τ in count units
  for every fractional skill. The decoder uses y and p+n. Grouped probes
  give such a vector if the sum of absolute group correlations exceeds
  2τ and the sum of absolute weights at each coordinate is at most one.
  The proof leaves the construction of a sufficiently small family of
  probes to the paper.
* `Probe.archive` proves the signed-difference identity when exposures
  agree and success counts may differ. `Probe.source_dependence`
  checks the rational scores in the example where a pooled rescue rate
  masks dependence on the original action.
* `Correlation.correlation` fixes a sign vector x, a perturbation bounded
  by 1/31 per coordinate, and a response probability in [0,1] for each
  sign query. Correctness with probability at least 2/3 outside a gap
  of √d/16 implies correlation at least √d/16 with the unperturbed
  signed sum under independent fair signs. `Correlation.prediction`
  extracts a bounded vector from a bounded response function, with the
  explicit inner-product inequality in `PredictionClaim`. Neither step
  assumes that the probabilities arise from particular source code.

## Additional finite bounds

* `Hidden.acceptedHidden` works without public column totals. Each
  address has two state labels. Both rows put the same mass there on
  opposite labels. These masses may vary with the input. For each ordered
  pair of distinct inputs, suppose some t or fewer addresses hold mass
  greater than εN on the first input and zero on the second. A query of
  size at most 2t separates the two tables. The finite uniform tape
  counting bound then applies. `Hidden.one_address` checks the required
  condition when each table is concentrated at a different address.
* `Multiplicity.countPairs` compares tags in a partial order. It assumes
  a finite family of nonnegative weights with total A. Each tag is hit
  with weight one, each pair of distinct comparable tags with weight at
  most 1/2, and incomparable tags are never hit together. For Aq+e
  objects, at least Aq²+(2q+1)e ordered pairs have first tag at most the
  second, including the diagonal. Constructing the required law and the
  minimax step are outside this statement.

## Boundaries of the verification

The files check finite mathematical statements. The general rate
theorems still rely on the written arguments for parameter choices,
probabilistic constructions, entropy and minimax arguments, and the
external combinatorial bounds. The checks do not certify the Python
implementations or parser traces. They cannot establish that a future
skill will have the postulated rescue probabilities or that a learned
policy will improve.
