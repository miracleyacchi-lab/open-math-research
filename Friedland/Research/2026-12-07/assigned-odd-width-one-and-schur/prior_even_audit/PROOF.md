# Audited even-square closure and an actual odd partial-rank theorem

2026-12-07 JST. This report combines mathematical proofs, independent reviews of their actual-factor hypotheses, exact integer certificate checking, and exact finite-field original-Jacobian certificates. It is not a Lean proof of the geometric statements and does not close the entire assigned parent. No literature-priority claim is made.

## 1. The unchanged target

The target is `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`, with exact original source blob `bc73a94c5ea4f7cc354ad490763be63b21276e26`. The unaccepted PR169348 children are not substituted for it.

For an ordered square format `(a,m,m)`, put

\[
N=am^2,\qquad r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\qquad D=2am^2+1.
\]

The required fixed factors have coordinates in `Fin D`. Their literal tangent map must be surjective over the complex numbers:

\[
(u,v,w)\longmapsto
\sum_{\ell=1}^r
\bigl(u_\ell\otimes y_\ell\otimes z_\ell
+x_\ell\otimes v_\ell\otimes z_\ell
+x_\ell\otimes y_\ell\otimes w_\ell\bigr).
\]

The factors are chosen before the universally quantified target tensor. The original hypotheses are `3<=a<=m`, `m<(a-1)(m-1)`, exclusion of `(3,2p+1,2p+1)`, `a!=5,6`, and `(a,m)!=(7,8)`.

We use `Spans(a,m,r)` for full span of this literal three-arm tangent map at actual factors. A reduced conormal computation is useful only after its nonzero minor has been transferred back to this map.

## 2. Main even-axis conclusion

**Theorem E.** For every even integer `a>=4` and every integer `m>=a`,

\[
\operatorname{Spans}\left(a,m,
\left\lceil\frac{am^2}{a+2m-2}\right\rceil\right)
\]

holds over the complex numbers. It has an exact `Fin(2am^2+1)` witness. Consequently

\[
\operatorname{grank}_{\mathbb C}(a,m,m)
=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

The `a=6` case is an additional consequence; that axis is excluded from the assigned parent. This theorem proves its even-axis sector, not the odd-axis sector or arbitrary rectangles.

### 2.1 Analytic coverage for all even a>=86

Write `a=2s`, `d=s-1`, and

\[
K(m)=\left\lceil\frac{sd^2}{m+d}\right\rceil,
\qquad R_a(m)=s(m-d)+K(m).
\]

The identity for `R_a` follows from `m^2=(m-d)(m+d)+d^2`.
The proof in `../continuation_quota/EVEN_THRESHOLD_43.md`, with the independent actual-factor audit in `../continuation_shared_geometry/SHORT_HEAD_AND_THRESHOLD_43_GEOMETRY_AUDIT.md`, covers all `s>=43` by three exhaustive integer ranges:

| Range | Actual full-span construction |
| --- | --- |
| `1<=K<=floor(d/2)` | Prescribed scalar kernels from generic Segre sections, distributed core, and a pooled extra block when required; the whole K plateau is covered. |
| `ceil(s/2)<=K<=2s` | Asymmetric quotas. A positive parity cap is confined to the first width of its plateau and is removed by disjoint components sharing a core label. |
| `K>2s` | Arbitrary-core uniform quotas, with refined width-three demand bounds valid already at s=43. |

There is no gap because `floor((s-1)/2)+1=ceil(s/2)`. The construction gives full tangent span in every range. Generic-corank divisibility is not required.

The refined integer proof treats the three demand ranges separately, with initial demands at least 11, 15, and 22. It preserves the exact geometric caps and proves the individual width-two quotas fit. Its 5,141 executed boundary certificates at `s=43,...,48` check the implementation; the arbitrary-s conclusion follows from the inequalities in the proof.

For the inherited tail, the substantive geometric dependency is justified explicitly. A generic ell-plane of scalar bilinear forms vanishing at the marked diagonal products, with `ell<=2d-3`, has a smooth irreducible common zero-pair variety. The finite base locus is checked by its full cotangent derivative map. Koszul cohomology supplies connectedness and the exact degree-(1,1) vanishing ideal. Both projections span their factors linearly; dominance is unnecessary. Actual independent zero pairs then prescribe the scalar kernel, including all projected inverse-basis minors. Each ordinary block targets one scalar and has its own variables. The pooled block satisfies the singleton, pair, and larger-subset image conditions of linear Hall--Rado. This is a joint actual-factor construction, not an assumption about independently general residual planes.

### 2.2 The width-two border is an exact implication

For every even `a=2s>=4`, `m>=a`, and `r>=s(m-d)`, a border of width two in both long factors has full span using the new-coordinate arms of the old r points and a additional full tangent points. Therefore

\[
\operatorname{Spans}(a,m,r)
\Longrightarrow\operatorname{Spans}(a,m+2,r+a).
\]

Here is the actual mechanism. Give the a new points first factors the coordinate basis, new heads `(1,t_i)` in both long factors, and old tails. In the dual border equations, the long arms at the i-th point leave two old covectors `p_i,q_i` and one corner coefficient `c_i`. Reserve `s-1` old coordinates in each covector. Tail monomials of degrees `2,...,s` in one factor and `s+1,...,2s-1` in the other make the remaining first-arm equations a polynomial of degree at most `2s-2`, evaluated at `2s-1` distinct nodes. Its triangular basis has degrees `0,...,2s-2`, so all reserved coefficients and the corner vanish. Each remaining old coordinate is killed by s old points pairing the first-factor coordinates; the two head directions give a nonsingular two-by-two matrix. The exact old-point count is `s(m-s+1)`.

The border minor and any old span minor are nonzero polynomials on the same irreducible space of old and new factors. Their opens intersect. Thus the explicit border witness need not use the previously selected old factors. Generate the requested border first and correct the remaining old-block tensor with the old tangents. The argument uses no auxiliary cross predicate or unaccepted reduction.

At the expected rank the necessary old count is automatic because `R_a(m)=s(m-d)+K(m)` with `K(m)>0`. The border reaches the next expected count exactly when `K(m+2)=K(m)`.

The complete reconstruction appears in `geometry/ASYMMETRIC_CORE_AND_EVEN_BORDER_AUDIT.md`; the pinned prior source is `../continuation_sources/universal_border.md`.

### 2.3 A mathematically finite remaining region

For `d>=4` the inherited short-head construction covers every width at least

\[
T(d)=\begin{cases}
2d^2+d-4,&d\text{ even},\\
2d^2+d-2,&d\text{ odd}.
\end{cases}
\]

For each fixed `s`, below this tail it is enough to check the first width of each parity and every strict drop of the correction in that parity:

\[
2s\le m<T(d),\quad
m<2s+2\ \text{or}\ R_a(m)<R_a(m-2)+a.
\]

Every other width follows by induction from `m-2`. This is a proof of a finite reduction, not an inference that a finite numerical scan continues forever.

Combining the s>=43 proof with this tail, only `5<=s<=42` is necessary. There are 46,569 widths before the tail in that interval, of which 9,308 are anchors and 37,261 propagate. The 9,308 anchors consist of 334 pure, 96 disjoint-component, 8,865 asymmetric-GUC, and 13 literal certificates. These counts describe this proof's finite reduction, not the number of formats unresolved in the literature.

For comparison with the concurrently saved source, we also reran and independently checked its larger range `5<=s<100`: 631,749 widths and exactly 90,343 anchors. The classification is:

| Certificate type | Number of anchors |
| --- | ---: |
| Pure compatibility | 1,427 |
| Disjoint components | 498 |
| Arbitrary-core asymmetric GUC | 88,405 |
| Direct original-Jacobian certificates | 13 |
| Total | 90,343 |

The source scan, independent certificate audit, exact schedules, residuals, and induction checks are recorded in `arithmetic/`. The same 13 literal formats occur in the smaller necessary range.

### 2.4 What an asymmetric-GUC certificate proves

Choose a core dimension `1<=h<=d`, and set

\[
W=m-h,\quad k=R_a(m)-sW,\quad e=d-h,\quad Q=h^2-k.
\]

There are `sW` pure points and k mixed core points. The finite certificate requires `1<=k<=h^2`, positive common quotient `U=Q-eF`, and block capacity

\[
L=\min\left(h,k,\left\lfloor\frac{d-2e}{2}\right\rfloor\right)\ge1.
\]

The filler width F is zero or at least two. The two angular widths obey `F+w_0+w_1=W` and `w_j=2q_{2j}+3q_{3j}>=2`. The correct unequal-width baseline is

\[
A_j=Q-eF-2e w_j.
\]

An active width-B block with l retained labels supplies `(2e+2l)B` scalar evaluation rows, including `2eB` when `l=0`. The condition `2(e+l)<=d` is exactly the disjoint row/column selection used by the actual strip interpolation. The inactive filler supplies `eF` evaluations on both scalar components. It is therefore incorrect to use the balanced baseline `Q-eW` separately at both angles when their widths differ.

The integer quotas x and y satisfy the individual caps `x_ij<=q_{2j}L`, `y_ij<=q_{3j}L` and aggregate caps `sum_i x_ij<=q_{2j}k`, `sum_i y_ij<=q_{3j}k`. The scalar residuals are recomputed as

\[
R_{ij}=[A_j-4x_{ij}-6y_{ij}]_+.
\]

For core owner count z, the previously proved actual core ranks are

\[
M(z)=\begin{cases}
0,&z=0,\\
\min(U,2h-2),&z=1,\\
\min(2U,2z(h-1)),&z\ge2,
\end{cases}
\qquad
J(z)=\begin{cases}
\min(U,z(2h-z-1)),&0\le z\le h,\\
U,&z\ge h.
\end{cases}
\]

The certificate checks `sum z_i<=k` and, for every pair, `R_i0+R_i1<=M(z_i)` and `R_ij<=J(z_i)`. These are precisely the local cuts for zero remaining conormal dimension.

Cyclic packing gives actual block allocations. A single epsilon with lower-envelope exponents realizes their head ownership and the independent core ownership. For one pair, different blocks have independent actual tail variables and supply its common and angular evaluation families. The final matrix separates by pair, so its whole-pair minor conditions and every needed strip determinant intersect on the common unrestricted factor space. This justifies the actual-factor implication. It would not justify arbitrary correlated different-pair shared cores. The special disjoint-component theorem separately handles the 498 shared cases under its explicit disjoint-support hypotheses.

### 2.5 The 13 direct certificates and the small axes

The residual finite formats `(a,m,r)` are exactly

```
(10,10,36), (10,16,64), (10,23,98),
(12,12,51), (12,14,62), (12,17,79), (12,18,85),
(14,14,69), (14,15,75), (14,17,88), (14,18,95),
(16,16,90), (20,21,147).
```

All have full original-Jacobian rank over GF(2) or GF(3). The same factors were independently regenerated and checked by low-pivot C++ word elimination and high-pivot Python integer elimination. They were not checked using a compressed conormal formula.

For a=4 the two parity bases are `(m,r)=(4,7),(5,9)`, because `R_4(m)=2m-1`. For a=6 the four bases are `(6,14),(7,17),(10,25),(11,28)`. For a=8 the exact seven bases are `(8,24),(9,27),(10,31),(15,50),(16,54),(33,121),(34,125)`. This follows directly from `K=ceil(36/(m+3))`; it stays one forever once `m>=33`.

The source's 22 positive certificates cover the 13 residual anchors, four a=6 bases, and five a=8 bases. They were reproduced exactly, including their unsuccessful preceding searches. Four fresh full original certificates cover the two a=4 bases and a=8 widths 33 and 34. Both independent implementations confirm ranks 64, 100, 8712, and 9248 respectively. Thus every small-axis base used here is a direct original-Jacobian certificate; the old grid and private growth certificates are unnecessary for this closure.

There are 26 positive full-Jacobian certificates in these two suites, each checked by both implementations. The original logs retain 31 and 108 search attempts; the additional suite retains 11 attempts. Failed specializations are not interpreted as generic rank obstructions. All successful actual factors, headers, hashes, and seeds are saved in `literal/`.

### 2.6 Returning to the exact bounded predicate

A full integer Jacobian modulo a prime has an integer maximal minor nonzero modulo that prime, so the same integer minor is nonzero over the complex numbers. More generally, an actual complex full-span construction makes a maximal minor of the original polynomial Jacobian nonzero. Its entries have total degree two, so this minor has total degree at most `2N`.

A nonzero polynomial of degree at most `2N` in each variable cannot vanish on all of `{0,...,2N}` in every variable. This follows by induction on the variables from the univariate root bound. Hence the exact fixed `Fin(2N+1)` factors exist, and their tangent surjectivity supplies the subsequent existential u,v,w for every target tensor.

The parameter-dimension lower bound is `ceil(N/(a+2m-2))`. The surjective differential of the sum-of-rank-one parametrization supplies the matching generic-rank upper bound. This proves Theorem E and its precise relation to the assigned bounded witness.

## 3. Odd axes: an actual partial-rank theorem

The main new odd statement applies to integers

\[
t\ge1,\quad1\le h\le t,\quad q\ge1,\quad k\ge0,
\qquad a=2t+3,\quad m=h+2q.
\]

Split the first factor into t two-dimensional summands and one three-dimensional summand. In each of q width-two head blocks put two pure points per paired summand and three per exceptional summand. There are `r_0=aq` pure points, with all their tangent arms. Add k generic core products with only their first-factor arms included.

**Theorem O.** The generic partial conormal dimension on this restricted actual-factor family is exactly

\[
\delta_{\mathrm{partial}}
=a\,[h^2-(2(t-h)+1)q-k]_+.
\]

The proof is `../continuation_coupled_rows/ODD_PARTIAL_RANK.md`, with independent geometric and arithmetic audits. Three points confined to a literal 3-by-2-by-2 product subspace lose three tangent dimensions. The new construction retains non-affine core tails. In canonical block coordinates its three exact remaining compatibility equations are

\[
\phi_j(v)+\psi_j(u)+F_j(u,v)=0\quad(j=1,2,3).
\]

After an actual strip interpolation and the ordered epsilon-then-eta limits, these become `-2F_1(U,V)`, `-3F_2(U,V)`, and `7F_3(U,V)`. They recover one common rank-one evaluation on all three components. Generic invertible commutators eliminate cross-head blocks without adding local compatibility equations. Each block then supplies `2(t-h)+1` common evaluation slots. Paired components give the same per-scalar count. A matching tangent-dimension lower bound proves exactness.

Two independent literal partial-Jacobian implementations checked 54 positive instances and six zero-tail controls at primes 1009 and 1013; all 60 predicted ranks agree. These are partial-rank checks, and many deliberately have positive corank. They are not 60 full-span certificates at critical rank. The general theorem is established by the actual-factor proof, not by extrapolation from these examples.

## 4. The exact odd problem still left

At the critical rank choose `k=r_crit-aq>=0`; this nonnegativity is a real extra condition. To be in the ordered parent also require `m>=a`. Let `sigma=r_crit(a+2m-2)-am^2` and `A=h^2-(2(t-h)+1)q-k`. Then

\[
aA=2k(m-1)-\sigma,
\qquad
\delta_{\mathrm{partial}}=[2k(m-1)-\sigma]_+.
\]

The first identity is signed, whereas a conormal dimension is nonnegative.

Let N_i be the actual allowed core tensor space of the i-th summand, and let R_i be its unique reconstruction to the head and strip coordinates using the actual pure equations. The omitted mixed long arms form the explicit map

\[
\Phi:\bigoplus_i N_i\longrightarrow
\bigoplus_{\ell=1}^k
\left((B/\langle y_\ell\rangle)^*\oplus
(C/\langle z_\ell\rangle)^*\right),
\]

with evaluations

\[
\Phi^B_\ell(F)(b)=\sum_iR_i(F_i)(x_{i\ell},b,z_\ell),\qquad
\Phi^C_\ell(F)(c)=\sum_iR_i(F_i)(x_{i\ell},y_\ell,c).
\]

The full original conormal is exactly `ker Phi`. The capacity identity does not prove this map injective. Its actual paired tail corrections, exceptional strip coefficients, and one proved coupled local rank calculation are written in `../continuation_coupled_rows/MIXED_MAP.md`. The one-block local rank `min(3(h-1),4k)` is explicitly conditional on the corresponding evaluation subdomain; it is not a global odd transfer theorem. Shared marks and first-factor coefficients must remain shared across all blocks.

Thus the next unresolved mathematical task is concrete: prove the required rank of this actual coupled map on the actual partial kernel, or identify an additional construction where it can be proved. Independently assigning favorable residual spaces would not solve it.

## 5. Formal verification and source cutoffs

The starting source head was `34cb28c2c7df8f5ec1212952f7b5f261f2d2b831`. The concurrent all-even closure was read at `ed3741841196fa3acf1520eb2624d465b0ca8a50`; its exact source copies are in `../continuation_closure_sources/`. The prior arbitrary-core audit is pinned to commit `9c574d7cfd732ac44a94823eb0d50a3483c4be4e`.

GitHub Actions run 47805406070, commit `72ff305aa587f4ee0d5e2f8e88296d75cfe5ebe7`, job 146581943027, was observed completed successfully, including version/module coverage, build, kernel-environment recheck, and axiom audit. The new module proves a signed integer budget identity and an abstract two-step finite induction. Its success does not formalize Theorem E, Theorem O, the Segre geometry, or the finite matrix certificates. Details are in `CI_STATUS.json`.

No new local Lean executable was available. No official submission, old-repository change, or acceptance of a reduction is claimed. The original assigned parent remains open because its arbitrary odd-axis cases are not all supplied by this work.

Primary background sources used in the geometric review are Friedland, [arXiv:0805.3777](https://arxiv.org/abs/0805.3777), and the Stacks Project [projective-space cohomology](https://stacks.math.columbia.edu/tag/01XS) and [Bertini discussion](https://stacks.math.columbia.edu/tag/0G4C). The new even closure is supported by the included proof modules and exact certificates, not attributed to those references as an existing published theorem.
