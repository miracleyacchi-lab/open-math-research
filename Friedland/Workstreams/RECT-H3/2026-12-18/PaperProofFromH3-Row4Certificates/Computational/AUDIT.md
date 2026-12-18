# Row 4 (smallWide): exact pure-gate stop and residual audit

Only the strict late row of the accepted dispatcher is studied:
\(13\le a\le24\), \(65\le b\), \(L+5\le c<(a-1)(b-1)\), \(E>3b\),
where \(L=a+b-2\), \(R=\lceil abc/(L+c)\rceil\), \(E=ab-R\).
No result about the other twelve fields is claimed.

## Necessary condition for the literal pure gate

The existing `PureGate.reserve` says \(2d_i+3\le M_i\).
The degree is \(d_i=(M_i+M_{i+1}-b)_+\) and \(\sum_i M_i=R\),
so \(2\sum_i d_i+3a\le R\) and \(2R\le\sum_i d_i+ab\).
Therefore \(3R+3a\le2ab\). Since \(abc\le R(L+c)\)
and \(a>0\), this implies
\((b+3)c+3L\le2bL\).
If \(c+10>2L\) then \(2L\le c+9\), and
\((b+3)(2L-c)\le9(b+3)<9L\) when \(a\ge13\);
this contradicts the previous inequality. The result is
\(c+10\le2L\), so `selectPure` returns no offset throughout the
entire upper flank and on the four top levels of the near band.
This is **not** any failure of the actual tensor-span target outside
this construction. It excludes pure-route search there.

`SmallWidePureStop150.lean` formalizes just those statements,
importing the existing `NearScan134`; it neither alters nor reproves
the existing geometric `grid_of_selectPure` bridge. Verification
evidence is in `Verify.log`; never treat a nonzero verifier result as
acceptance.

## Exact bounded work remaining, not a completeness proof

`OPENBLAS_NUM_THREADS=1 python3 scan.py` independently evaluates
the arithmetic of `scanPure` on the closed near band
\(65\le b\le599, L+5\le c\le2L-6\), checking
all allowable offsets (selecting the least). It finds 517,391 format
successes and 1,655,779 selector failures out of 2,173,170 formats.
This script only uses exact int64 arithmetic on those bounded inputs.
It is not Lean verification of those 517,391 formats. The archived
paper prioritizes other gates before pure and credits pure with
384,431, not 517,391. The 109 explicit residuals (7 plain, 102 paired)
are **after all the paper's other gates**, not after the pure-only gate.
The bounded pure cover is thus not a completion of either the near
flank or row 4.

At fixed \((a,b)\) any two adjacent \(c\)'s in this near band
differ by more than one before taking the ceiling: the increment is
\(abL/((L+c)(L+c+1))\); \(ab>9L\) since
\((a-9)(b-9)>63\), and both denominator factors are at most \(3L\).
Thus rank-plateau projection removes no near cases. Avoid representing
this recoding as a check-count reduction. The endpoint tuple pilot
from `python3 tuples.py` records 1360 of 3504 near-band formats for
\(65\le b\le68\) (including an offset for each); it is offline
arithmetic evidence only. Use existing sound geometric implication
for witnesses, and do not infer monotonicity of its guard from run
compression.

`python3 count_windows.py` computes exact numbers of nonempty rank
intervals and third axes, after strict eligibility and \(E>3b\):

| Widths | Near intervals/formats | Upper intervals | Upper formats |
| --- | ---: | ---: | ---: |
| 65--273 | 440,154 | 1,149,507 | 1,491,303 |
| 274--599 | 1,733,016 | 4,481,354 | 5,640,576 |
| 65--68 (pilot) | 3,504 | 9,280 | 12,952 |

The genuine paper route for the first finite upper slice is
MARKED_ATLAS; for the second it is NARROW_FANS plus CORE_FANS.
For every \(b\ge600\) the paper has two analytic near branches
(NINE_TWENTYFOUR/SEAM_9_24 with split \(4(c-L)\le3b\)) and CORE_FANS
above. All those geometric dependencies and bounded test inputs still
need to be connected to the final Lean field; these counts do not
prove `smallWide`.

Primary paper dispatcher: integration commit
`238ea2f69ad5f8841cf4e463671c50baddb8f194`;
archived selectors: `twelve-sixtyfive-and-seam-atlas/near12.log`
and `near12.py` at pinned NEAR12 commit
`1660eff1a996e3ec08a68beabc19a621409667b0`.
