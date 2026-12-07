# Independent review of the extended odd partial theorem

2026-12-07 JST. Reviewed `../EXTENDED_PARTIAL_THEOREM.md` in full.
Result: **PASS; no mathematical correction required.**
Reviewed source SHA256:
`c5898a185c5b5c75479d3f28da032c82cbe4d5b0ec2b17bc3a70df0203492dd9`
(7,469 bytes; Git blob `ae1dafd73585f28097c702b099016b0c57a52a0d`).

The two-dimensional summand's witness gives `4t+2` independent strip
rows: the first `t` pairs of tail coordinates supply four pivots each,
and the unused `(t+1)`st coordinate supplies two more. Its coefficient
map is surjective onto the external equations, so every core value lifts.

The exceptional three-dimensional summand supplies six pivots at each of
the first `t` coordinates. After dividing the exact curvature equations
by `epsilon`, their three leading strip rows use the unused coordinate
`t+1` and are independent of those pivots. Thus the `6t+3`-row strip
coefficient map is genuinely surjective, not merely a dimension estimate.
Its core right sides do not introduce an additional compatibility condition.

The cross-head equations have unchanged invertible coefficient matrices;
tails enter their right sides only. They add no condition on core or
free local strips. The partial conormal separates by first-factor summands,
so the pair and exceptional rank minors and all reconstruction determinants
can be intersected on the same actual parameter space.

The generic marked first arms remove exactly `ak` core dimensions when
`k<=h^2`, and leave the homogeneous strips untouched. Hence the formula
`a(h^2-k)+a(2h-2t-1)q` and the stated restriction surjection are correct.
The optional saturation extension for more than `h^2` marks is also
correct for first arms only.

This review does not infer injectivity of the omitted mixed long arms.
Their subsequent strip elimination and Schur-map analysis have separate
proofs. No new numerical test was used for this review.
