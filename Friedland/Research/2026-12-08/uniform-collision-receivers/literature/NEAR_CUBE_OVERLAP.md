# Near-cube coverage and the remaining construction question

2026-12-08 JST. This note checks the actual scope of the near-cube experiment
in `collision-normalized-jets/PROOF.md`; it does not assert that its uniform
collision determinant has been proved.

## 1. The format is already a known perfect family

Friedland, *On the generic and typical ranks of 3-tensors*,
[arXiv:0805.3777v5, Section 5, equation (5.6)](https://arxiv.org/html/0805.3777v5),
states that the affine format `(n-1,n,n)` is perfect when `3 | n`.
The preceding sentence identifies these as known theoretical results, and
the citation following (5.9) attributes (5.3)--(5.6) to reference [28].
Thus, with

\[
m=3(G+1),\qquad a=m-1,\qquad r=m^2/3,
\]

the equality
\[
\operatorname{grank}(a,m,m)
=\frac{am^2}{a+2m-2}=\frac{m^2}{3}
\]
is an existing result. The rank statement does not require `G` to be odd;
odd `G` selects the odd-first-dimension subfamily used in the current
research. It is inappropriate to count a proof of this format as new
coverage of previously unresolved Friedland cases.

## 2. The repository's earlier partial-tangent and divisibility theorems
also cover the family

Assume `G >= 1`, so `m >= 6`. Use `G` first-factor groups of dimension three
and one of dimension two. Give each triple `m+1` pure marks and the pair
`2(G+1)+1` marks. All marks are pure, and their total is

\[
G(m+1)+2(G+1)+1=3(G+1)^2=r.
\]

Retain all actual first-factor arms at every mark. Put
\(H=m^2-r=6(G+1)^2\) and \(L=2m-2=6G+4\).
The prior exact local formulas give conormal dimensions

\[
[3H-(m+1)L]_+=2,
\qquad
[2H-(2G+3)L]_+=0.
\]

For the triple, `t=m+1` lies in the proved range
`m+1 <= t <= floor(4m/3)`; for the pair, `2G+3 <= m`.
Consequently the generic conormal of the unrestricted actual tangent
map has dimension `delta <= 2G`. The nonzero local minors coexist on
the same actual-factor parameter space: each local construction permits
the other marks as external first-factor-only arms, and the product of
the nonzero polynomial minors is nonzero in that common integral domain.

The prior primitive Pluecker theorem gives
`gcd(r,m) | delta`. Here `r=m(G+1)`, so `m | delta`, whereas
`0 <= delta <= 2G < m`. Hence `delta=0`.

The relevant dependencies are:

- `../../overmarked-square-tiles/PROOF.md`, the uniform three-slice partial
  tangent theorem and shared-factor minor argument;
- the earlier exact pair theorem, as used in that file;
- `../../quadruple-satellite-merging/PROOF.md`, the actual pure-allocation
  corank bound and the composition with divisibility;
- `../../../2026-12-05/primitive-plucker-corank-divisibility/PROOF.md`,
  Section 1.

The divisibility proof uses the unrestricted generic factor variables.
After removing a common polynomial gcd from a rational conormal wedge,
its primitive coordinates have the same degree `d_m` in every marked
long factor. `SL_m` covariance, applied to a central `m`th root of unity,
gives `r d_m + delta = 0 mod m`. This argument does not impose a spurious
permutation symmetry on a fixed numerical sample or a restricted
collision family.

This composition does not introduce a new external proof dependency.
It is a consequence of the cited earlier internal theorems and should be
recorded as a scope correction and a useful reduction, not a new local
rank theorem.

## 3. What remains open in the collision approach

The frozen experiment instead gives the pair one fewer pure point and
uses one genuinely mixed point. Its limiting dimensions are
`2` for each triple and `4(G+1)` for the pair, totaling `L`. Proving that
the actual mixed arms detect these limiting kernels jointly for arbitrary
`G`, with the same long factors throughout, is a stronger statement about
that restricted construction. Neither the known rank formula nor the
pure-allocation/divisibility argument proves that particular joint minor
nonzero. The finite certificates at `G=1,3,5,7` remain finite certificates.

The useful next goal is a receiver or local partial-tangent theorem that
also applies when this divisibility argument leaves a positive possible
corank. General correlated mixed-arm independence is still not a
consequence of separate local ranks and their summed dimension bound.
