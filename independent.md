# An archive without column totals

The decoder knows the ordered alphabet of size \(d\), equal exposure
\(N\), equal failure count \(r\), maximum support \(k\), tolerance
\(\delta=\varepsilon N\) in counts, and the agreed codec. It receives
neither column frequencies nor the support of the observed failures.
This experiment uses equal failure counts. The date experiment allows
different counts and its standalone difference code covers that larger
family.

Run `python -B blind.py` for the independent codecs and small tests.
The default command uses Python 3.10+ and only the standard library.
`python -B blind.py --review` adds checks of the neighboring
`exact.py` and `probes.py`. All reported checks ran under CPython
3.13.17. For example, the following code decides between two historical
rows without transmitting their column totals.

```python
from blind import Codec

code = Codec(d=3, r=4, k=2, delta=2, method="weak")
message = code.encode((0, 1, 3), (4, 0, 0))
assert code.decide(message, (1, 0, 0)) == 1
print(code.bits, len(message))
```

Actions are numbered zero and one. Exact ties in the decoded score select
zero. Use integers, rational strings or `Fraction` values. The cost of
the shared protocol and state dictionary is excluded. Each message is
an actual byte string with final-byte padding.

## Three representations

Let \(a=x-y\), \(Q=1+\lfloor\delta/k\rfloor\), and suppose
\(1\le k\le d,\ d\ge2,\ 0\le\delta<r\). With no possible forced
choice, the implemented degenerate cases return an empty string.

* **Weak composition.** This implements the truncation construction in
  the no-column analysis. Floor the magnitudes of the signed counts
  divided by \(Q\), separate their positive and negative digits, and
  append a slack digit to reach \(s=\lfloor2r/Q\rfloor\). The frame
  indexes \(\binom{2d+s}{s}\) weak compositions. Some indices can never
  be emitted. Each original coordinate differs from its decoded digit
  times \(Q\) by at most \(Q-1\). The code checks digit errors and
  tests decisions under the original count tolerance, including equality.
* **Direct differences.** The positive and negative parts have a common
  mass \(t\le r\). For \(t>0\) partition the messages by \(t\) and
  the support sizes \(p,q\). The two supports are disjoint. Rank their
  positions, then the two positive integer compositions of \(t\).
  Reserve one more index for the zero vector. To recover equal rows of
  mass \(r\) from any such difference, add the same \(r-t\) tokens to
  both parts at a common state. The implemented count is
  \[
    C(d,r)=1+\sum_{t=1}^r
    \sum_{\substack{1\le p,q\le t\\p+q\le d}}
       \binom dp\binom{d-p}q
       \binom{t-1}{p-1}\binom{t-1}{q-1}.
  \]
  This measures a representation of the entire difference vector.
  An action-only record can be shorter. For instance, \(d=2\) needs
  just the sign of one difference, with a free choice at zero.
* **Balanced rounding.** This is an additional implementation control.
  Start from the same floors, then bring each side's total up to
  \(\lfloor t/Q\rfloor\) by assigning one unit to each of the largest
  remainders, breaking ties by state index. The deficit is the floor
  of the sum of the remainders divided by \(Q\), so only nonzero
  remainders receive increments. The same per-coordinate error test
  applies. Send the resulting zero-sum vector with the direct rank at
  capacity \(\lfloor r/Q\rfloor\). This comparison concerns message
  length, without a claim of faster ranking or lower empirical loss.

The ranker for direct and balanced differences iterates over blocks of
support sizes and masses. It is intended for small examples. Neither
additional implementation is a formal proof in Lean.

## When does compression save space?

The first savings occur at multiples of \(k\) in count units, since the
step size changes only there. Entries below give the *first* tolerance
\(\delta<r\) with a strict saving over the direct archive, followed by
the resulting number of bits or bytes. The search uses the exact integer
alphabet sizes and rounds to whole bits, then whole bytes.

| \(d,r,k\) | Direct bits / bytes | Weak, first bit saving | Weak, first byte saving | Balanced, first byte saving |
| --- | ---: | ---: | ---: | ---: |
| 2, 8, 2 | 5 / 1 | none | none | none |
| 4, 4, 3 | 9 / 2 | none | none | 3 → 1 |
| 12, 48, 3 | 56 / 7 | 6 → 52 | 9 → 6 | 3 → 6 |
| 12, 384, 3 | 89 / 12 | 18 → 88 | 18 → 11 | 3 → 10 |
| 12, 48, 12 | 56 / 7 | 24 → 52 | 36 → 6 | 12 → 6 |
| 64, 8, 2 | 66 / 9 | 2 → 42 | 2 → 6 | 2 → 5 |
| 64, 8, 8 | 66 / 9 | none | none | none |

For \(d=12,r=48,k=3\), the weak code at \(\delta=6\) saves four bits
but still occupies seven bytes. If \(k\ge r\), then \(Q=1\) throughout
the nontrivial range. These specific quantizers do not save space in
that regime. A direct choice of the smaller codec can be made from
public parameters, since the widths are independent of the particular
history.

The balanced control can improve or harm a specific decision. With
\((d,r,k,\delta)=(3,4,2,2)\), rows \((0,0,4),(1,1,2)\) and the first
state queried, weak truncation loses one count and balanced rounding
loses none. With rows \((0,1,3),(2,0,2)\) and the first two states
queried, weak loses none and balanced loses one. Both losses lie within
the permitted band.

## Verification and boundary checks

The standalone check enumerated 643 ordered row pairs across five small
settings, including zero-mass rows. It grouped identical differences,
compared their count with the direct archive size, and checked 12,033
encoded frames and 374,277 decisions over weights in \(\{0,1/2,1\}\).
For \((0,0,4),(1,1,2)\), querying the first two coordinates under
\(\delta=2\) ties after weak truncation and loses exactly two counts.
That is admissible. A strict inequality at the acceptance boundary
would change the problem.

The optional review ran an independent response-vector enumeration on
tiny binary cases. It generated both rows before filtering on column
totals. For every admissible response vector it calculated the tables
covered by the response, then used repeated unions until all tables
were covered. All 68 case-threshold combinations and 1,180 decoded
actions agreed with the graph solver. A separate rerun of
`python -B check_exact.py` gave 20 cases, 99 cover problems and 44,013
decoded actions.

High-tolerance probes require a distinction between a deterministic
search and random draws. With \(c=(1,1,1,1),k=2,\eta=1/128\), first row
\((1,0,1,0)\) and query \((0,1,0,1)\), repeating the zero seed 13 times
returns the wrong sign. Exactly half the individual seeds fail there.
The deterministic search succeeds. A repeated fixed seed does not
satisfy the independence condition in the public trial argument.

The hash audit checks 180 exact parameter combinations. They include
six with \(\alpha u=1\), zero tolerance, and non-square support sizes.
For the signed hash estimator, the reversed ordered pairs in the
variance calculation cannot be dropped. Take three queried unit digits
and unit query weights. With \(b\) buckets the estimate is the sum of
squared signed bucket occupancies. The error is twice the sum of three
pairwise sign products times their corresponding collision indicators.
The variance is \(12/b\), above the putative \(9/b\) bound without the
factor two and below \(18/b\) with it. Enumeration confirms these
moments for \(b=1,2,3,5\). These deliberately small bucket counts
test the calculation. The protocol itself uses many more buckets.

These checks concern explicit messages, selected proof steps and finite
decision tests. They do not implement the full randomized protocol,
construct the private tape list, or establish the asymptotic rates by
enumeration.
