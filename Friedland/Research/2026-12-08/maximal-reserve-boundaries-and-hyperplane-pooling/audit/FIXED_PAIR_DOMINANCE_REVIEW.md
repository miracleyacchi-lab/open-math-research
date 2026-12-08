# Fixed-pair Grassmann dominance obstruction: independent mathematical review

2026-12-08. Reviewed `../joint/FIXED_PAIR_DOMINANCE_OBSTRUCTION.md`, SHA256
`85b98d17408c80160f5d0e685b8157e16e1f77b64a9824a833029ef935a89021`.

The dimension obstruction and its example are correct as stated. With all
long-factor pairs fixed, a group's conormal and one evaluation image depend
on only `t+1` projective first vectors of dimension `d-1`. The outside full
first-factor arms use no outside first vectors. Hence the image dimension
cannot exceed `(t+1)(d-1)`; full Grassmann dominance requires
`delta*(L-delta)<=(t+1)(d-1)`.

For `a=9`, even `m>=70`, the exact ceiling is `r=9m/2-15`. The `4+3+2`
floor allocation has counts `2m-7,3m/2-5,m-4`, leaving one mixed mark.
Substitution into `d*(m^2-r)-(2m-2)*t_d` gives the three conormal dimensions
`46,0,m+22`. The local promotion ranges remain valid. The total `m+68` is
at most the target dimension `2m-2`, with equality at `m=70`.

The pair group's Grassmann-dimension excess is `m^2-3m-525`; the
four-dimensional group's is `86m-2190`. Both are positive throughout the
claimed range. Thus varying only the first vectors, with common long pairs
fixed, cannot make either image family dense in the corresponding entire
Grassmannian.

This does not prevent the two restricted image families from meeting the
open set of transverse pairs. It consequently gives no tensor defect and
does not exclude a proof obtained by varying the shared long pairs jointly.
The displayed statement keeps this distinction correctly.

The preceding algebra was checked independently. The author's separate
1000 integer controls were not replayed by this reviewer. The exact local
partial-tangent formulas and promotion results remain the pinned dependencies
specified in the reviewed source; this note is not a reproof of those
earlier geometric theorems.
