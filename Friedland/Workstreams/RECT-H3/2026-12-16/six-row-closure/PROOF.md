# Six rows: every admissible width and third axis

**M+C.** For every integer `6 ≤ b < c < 5(b−1)`, the generic complex rank of a tensor of size `6 × b × c` equals `R=ceil(6bc/(b+c+4))`. This is also true at `c=5(b−1)`. Equivalently for the strict six-row H3 claim, the R actual rank-one tangents can span the full `6bc`-dimensional ambient vector space, with an integer-grid witness.

Write `L=b+4`, `t=c−L`, `E=6b−R`. The following partition covers every strict format:

1. `c<L` and `c=L` are covered separately by the archived short-third and diagonal theorems.
2. `b≤30` is covered by the archived six-row small window, and `E≤2b+1` by the unconditional second-width and adjacent-seam results.
3. `c≥2b`, `b>30`, `E≥2b+2`: write `c=2b+s`. Section 5 of [SIX_GATES](SIX_GATES.md) implies `0≤s≤4`. For `b≥4320` the earlier integer-centred construction applies; for `31≤b<4320` every candidate passes an exact sufficient gate, with zero misses. This finite comparison selects proofs, rather than extrapolating matrix ranks.
4. `L<c<2b`, `b≥2600`: the archived low diagonal, mixed and repeated-eigenslot strips (including the six-owner overlap in LOW_DIAGONAL §4) prove `1≤t≤b−330`. The exact bridge replay also covers that overlap. For `t≥b−330`, use the genuine six-row lower-flank proof [SIX_GATES §4](SIX_GATES.md#4-analytic-six-row-lower-seam).
5. `L<c<2b`, `31≤b<2600`, `E>2b+1`: the exact sufficient mixed and repeated gates in [SIX_GATES](SIX_GATES.md) leave only formats in the verified residual log. The 45 residuals with `t≤20` are covered by [GAP](GAP.md) for all widths; the remaining 55 are explicitly included in its 97-triple list. The script [check-lists.py](check-lists.py) verifies the list equality and split, rather than assuming completeness of the 97 triples.

The theorem at the upper boundary uses the separately archived boundary proof. In each strict branch the full rank concerns the literal tangent matrix; a nonzero full minor has integer coefficients and total degree at most `12bc`. Iterated univariate interpolation gives a nonzero evaluation on the grid `{0,…,12bc}`. The lower generic-rank bound is the standard dimension count for fewer than R tangents (equivalently, parameter-count bound for secant varieties).
