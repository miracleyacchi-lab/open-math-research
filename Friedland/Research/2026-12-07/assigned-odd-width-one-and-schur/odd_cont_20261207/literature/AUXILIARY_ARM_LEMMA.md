# A uniform partial-tangent lemma at a multiple of the first dimension

2026-12-07. Paper-level proof built from the explicitly audited paired-strip and three-point curvature calculations. This is an auxiliary-arm theorem and a precise AOP reduction tool. It does not prove the arbitrary odd-axis parent, and no literature-priority claim is made.

## 1. Definitions and statement

Work over an algebraically closed field of characteristic zero. For vector dimensions `(c,m,m)`, let

`T_c(m;v,u)`

mean that `v` generic full Segre tangent spaces and `u` independently generic first-factor-only arms span their expected dimension

`min(c*m*m, v*(c+2*m-2)+c*u)`.

Here `c>=2`, `m>=1`, and `v,u` are nonnegative integers. The first-factor arm at a product `(y,z)` is `F^c tensor y tensor z`. This is Abo–Ottaviani–Peterson's `T(c-1,m-1,m-1;v;u,0,0)` in their projective-dimension notation [AOP, Definition 3.2].

**Theorem.** Let `q>=0` and `u>=0` be integers. Every superabundant statement

`T_c(m;c*q,u)`, that is, `q*(c+2*m-2)+u >= m*m`,

is true.

More precisely, if `q>=1`, `h=m-2*q>=1`, and

`u >= max(0, q*(2*h-c+2))`,                         (1)

then its exact generic conormal dimension is

`c * [h*h + q*(2*h-c+2) - u]_+`.                  (2)

If `2*q>=m`, the `c*q` full tangents alone fill. If `q=0`, the first arms alone have dimension `c*min(u,m*m)`, so the superabundant assertion is immediate.

The hypothesis in (1) is automatic in every superabundant case with `h>=1`, because superabundance is exactly

`u >= h*h + q*(2*h-c+2)`.

If the right side is negative, its value without `h*h` is also negative, and `u>=0` still implies (1).

## 2. The three-dimensional block: one fewer external point

First take `c=3`, `v=3q`, and `h=m-2q>=1`. Split the two long spaces into `q` head blocks of dimension two and a common core of dimension `h`. Put three full points in each head block. In that block choose a first-factor basis `x_1,x_2,x_3` and, for a witness, long factors

`y_1=e_0, y_2=e_1, y_3=e_0+e_1+epsilon*U_1`,

`z_1=f_0, z_2=f_1, z_3=f_0+f_1+epsilon*V_1`,

where `U_1,...,U_h` and `V_1,...,V_h` are core bases. Denote the three scalar core tensors by `F_j`, and their local strip covectors by `phi_j,psi_j`.

The exact own-point elimination from the previous odd partial-rank proof gives

`phi_j(epsilon*V_1)+psi_j(epsilon*U_1)+epsilon^2 F_j(U_1,V_1)=0`.

For nonzero `epsilon`, divide by it. At zero the equations become

`phi_j(V_1)+psi_j(U_1)=0`, for `j=1,2,3`.          (3)

Use **exactly `2h-1` distinct external first-arm points** for this block:

- `h` points with heads `(e_0,f_1)` and tails `(U_j,V_j)`, `j=1,...,h`;
- `h-1` points with heads `(e_1,f_0)` and tails `(U_j,2V_j)`, `j=2,...,h`.

There is no second-edge point at `j=1`. At `epsilon=0`, the first-edge scalar equations are

`psi_1(U_j)+F_1(U_j,V_j)=0`,

`phi_2(V_j)+F_2(U_j,V_j)=0`,

`phi_3(V_j)-psi_3(U_j)+F_3(U_j,V_j)=0`.

For `j>=2`, the second edge adds the same invertible equations used in the prior interpolation: in component 3 they have coefficient pair `(-2,1)` against `(phi_3(V_j),psi_3(U_j))`; in components 1 and 2 they solve the complementary strip coordinate directly. For `j=1`, (3) supplies the missing equation. The component-3 matrix there is `[[1,-1],[1,1]]`, with determinant two. Components 1 and 2 are triangular. Hence all six `h`-dimensional strip covectors are uniquely solved, with **no condition left on the core**.

The selected square strip determinant is nonzero at `epsilon=0` after the legitimate row division, and therefore at generic nonzero `epsilon`. No independent residual-plane assertion is used.

Allocate disjoint lists of `2h-1` external first-arm points to the `q` blocks. This consumes exactly `q(2h-1)` of the `u` available points. Every remaining first-arm point can be placed directly in the common core. Its three rows are the same rank-one product evaluated on all three scalar core components. Those products can be chosen independently and span the `h*h`-dimensional matrix core. Thus the remaining dimension is at most

`3 * [h*h + q*(2h-1) - u]_+`.

The reverse inequality is the ordinary tangent-plus-arm dimension bound, so equality holds whenever `u>=q(2h-1)`.

Unlike the earlier construction that used `2h` external points and left one curvature evaluation, this construction uses the curvature equation inside the square strip solve. It needs no second tail-scaling parameter: all additional arm points are already literal core products.

## 3. Cross-head consistency and shared parameters

At zero tails, the long-arm constraints on a cross-head block between two three-point blocks reduce to

`[L_b,L_c]w=0`,

where each `L_b` is conjugate to a fixed three-by-three diagonal operator with distinct eigenvalues. There is a nonempty open condition that this commutator be invertible. An explicit pair is

`M=diag(0,1,2)`, `N=S*M*S^(-1)`,

`S=[[1,1,0],[0,1,1],[1,0,1]]`, with `det[M,N]=-1`.

All finitely many pairwise nonzero determinant conditions coexist on the irreducible space of first-factor bases. Fix such bases for the head blocks. Introducing the actual `epsilon` core tails changes only the right sides of these equations, not their invertible cross-head coefficient matrices. Thus arbitrary local core and strip values extend uniquely to the cross-head entries. There are no additional cross-head compatibility conditions.

An external first-arm point assigned to a block has head support only in that block. Its radial equations involve that block and the common core, and never the eliminated cross-head entries. The external point lists are disjoint, while the common core is deliberately shared. Each block's first-factor basis differs only by an invertible coordinate change on the same three scalar core tensors. Finally, all supplementary core-arm products are chosen together on this one common core. These facts establish one genuine simultaneous parameter witness, rather than an intersection argument for independently prescribed kernels.

The complete system is a rational row-equivalent system for nonzero `epsilon`. Its nonzero limit minor lifts to a nonzero rational minor and then to actual factor values.

## 4. Paired components and arbitrary first dimension

The corresponding paired fact is elementary. In vector dimensions `(2,m,m)`, put `2q` full points in heads of width `2q`, with distinct first-factor slopes, and use a common core of dimension `h=m-2q`. Their head-by-head conormal entries vanish. A derangement of the heads and `2qh` independently chosen external first-arm points solve all strip variables. Any further external point can lie in the core and supplies the same rank-one evaluation on the two scalar components. For `R>=2qh`, the exact conormal dimension is

`2 * [h*h+2qh-R]_+`.                              (4)

For even `c`, split the first factor into two-planes. For odd `c>=3`, use two-planes and one three-plane. Give a summand of dimension `d=2 or3` exactly `dq` full points. All other full points supply first arms on this summand, in addition to the original `u` arms.

A paired summand sees `R_2=(c-2)q+u` external first arms, and a three-dimensional summand sees `R_3=(c-3)q+u`. Condition (1) is exactly the condition that `R_2>=2qh` and `R_3>=q(2h-1)`, respectively. Formula (4) and Section 2 therefore give the same scalar residual

`[h*h+q(2h-c+2)-u]_+`

in each first coordinate. Their sum is (2).

The underlying parameter family fixes only the first-factor summands; the long factors remain unrestricted. The full partial system is block diagonal by first summand. Consequently the separate nonzero rank minors coexist on that irreducible parameter space. This argument proves partial tangent rank and does not assert transversality of any additional arms coupled across summands.

## 5. The regime `2q>=m` and the known odd three-factor exception

In dimensions `(2,2q,2q)`, `2q` full points with matching head coordinates and distinct first slopes span all entries. In dimensions `(3,2q,2q)`, take `q` three-point head blocks with no core: the own blocks are killed by their own full tangents, and the cross blocks by the invertible commutators of Section 3. Thus `3q` full points fill as well.

Project both long vector spaces from dimension `2q` onto dimension `m`. The image of the full tangent span is the whole target and is contained in the span of the projected point tangents. This proves full span at the same point count whenever `2q>=m`. Combine these two- and three-dimensional first summands to handle every `c>=2`.

This projection argument does not assert the false expected rank for `(3,m,m)` with odd `m`. If `m=2p+1` and `2q>=m`, then `q>=p+1` and the point count is at least `3p+3`, strictly beyond the known defective critical count `3p+1`. If `2q<m`, the theorem uses full-point count `3q`, never that exceptional residue. Friedland's equations (5.3)–(5.4) record the parity distinction as a consistency check; it is not needed as an unproved input to this construction.

## 6. Exact AOP consequence and limitation

AOP's splitting theorem requires both partial children to be true and superabundant. For a square parent of first dimension `a`, total full points `r`, and a split into first dimensions `b` and `a-b`, allocate `v` points to the `b` child. Put

`J=2m-2`, `L=m*m-r`, `sigma=r*(a+2m-2)-a*m*m`.

The two required numerical conditions are exactly

`v*J >= b*L`, `(r-v)*J >= (a-b)*L`.                (5)

The theorem above certifies the `b=3` child whenever `v=3q` and the first inequality holds. The smallest such count is `v=3*ceil(L/J)`. The other child is numerically superabundant precisely when

`3*(J*ceil(L/J)-L) <= sigma`.                     (6)

Even when (6) holds, the even child has fewer full tangents plus extra first arms. Ordinary even-square generic-rank closure alone does not certify that auxiliary statement. When (6) fails, this multiple-of-three AOP allocation is numerically impossible regardless of the geometry of the children.

At a perfect count `sigma=0`, every first-axis AOP split must satisfy equality in (5), hence `v=b*r/a`. Thus `a` must divide `b*r`. If `gcd(a,r)=1`, **no proper first-axis split is numerically admissible**. This is a limitation of this splitting method, not a tensor-rank defect.

There is a uniform infinite obstruction to relying exclusively on such first-axis splits: for any odd `a>=5`, put `d=a-2`, `u=(a*d-1)/2`, `m=d*u`, and `r=u*u`. Then `r*(a+2m-2)=a*m*m` and `gcd(a,r)=1`. Hence every proper first-axis abundance-preserving split is blocked, including even-plus-three and even-plus-one. A proof of the full odd parent must therefore use other-factor induction, genuinely coupled terms, or additional geometric information beyond those first-axis splits.

### A completely proved two/three-component sufficient menu

The paired argument also proves every superabundant `T_2(m;v,u)` with `v>=2`. If `v<=m`, use `v` heads, a derangement, and core dimension `m-v`; superabundance supplies `u>=m(m-v)>=v(m-v)`, enough external points for its square strip solve. If `v>=m`, ordinary matrix-pencil tangents already fill.

Therefore for odd `a>=5`, `m>=a`, and expected `r`, put `p=(a-3)/2`, `J=2m-2`, and `L=m*m-r`. A sufficient condition for full actual tangent span is

`p*ceil(2L/J) + 3*ceil(L/J) <= r`.                 (7)

Use `p` paired first summands with `ceil(2L/J)` full points each, and one three-dimensional summand with `3*ceil(L/J)` full points. Any unused points contribute only their first arms. Each summand is superabundant and covered by the preceding proved lemmas. The first-summand system is block diagonal, so its nonzero minors coexist. This is a sufficient menu, not a characterization of generic rank.

In particular, every format with `a` dividing the expected `r` follows directly from the main theorem with `c=a`, `q=r/a`, and `u=0`. This is a uniform residue criterion; it is not restricted to the two example families previously displayed in the odd partial-rank note.

## 7. Executed arithmetic checks and limitations

`check_arithmetic.py` checked the identities and integer gates for all odd `a=5,...,101` and all `a<=m<=2a^2`, a total of 351134 formats. There are 388 perfect counts in that range, including 164 with `gcd(a,r)=1`, for which every proper first-axis split is numerically blocked. The raw three-plus-even numerical gate holds in 183541 cases; the multiple-of-three allocation gate (6) holds in 88111. These two counts are **not** geometric coverage counts: their even auxiliary child is not proved merely by ordinary even-square closure.

The completely proved sufficient menu (7) holds in 3296 cases, including all 3149 with `a|r`. These are counts for this menu only, without a novelty comparison against existing classical results or the project's other constructions. The script also checked 499 instances of the uniform perfect obstruction and 15525 exact auxiliary-budget identities. All assertions passed. The finite arithmetic checks are an implementation audit; the arbitrary-parameter claims above have direct proofs.

`check_auxiliary_literal.py` separately reconstructed the original three tangent arms at every full point and only first arms at the `u` external points. It uses the actual two-edge factors with the second edge omitted at core coordinate one, and nonzero curvature parameter `epsilon=1`. Across 14 choices of `(q,h,u)` at each of GF(1009) and GF(1013), all 28 literal ranks agree with (2), including nonzero residuals and exact saturation. No rank retry or first-basis resample occurred. The largest matrix has 261 rows and 243 columns. All actual full-point factors and extra first-arm products are saved in `auxiliary_literal_results.json`. These are checks of the specific construction and implementation, not a finite substitute for the proof.

## 8. Primary sources actually inspected

- H. Abo, G. Ottaviani, C. Peterson, *Induction for secant varieties of Segre varieties*, arXiv:math/0607191v3. Definition 3.2 defines the partial statements; Theorems 3.4 and 3.5 impose the two respective abundance hypotheses. <https://arxiv.org/pdf/math/0607191>.
- S. Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777v5, Section 5, equations (5.3)–(5.4), for the exceptional three-dimensional parity case. <https://arxiv.org/pdf/0805.3777>.

The uniform auxiliary-arm construction and the integer reductions above are proved here directly. The literature check was targeted; no exhaustive novelty claim is made. Local provenance for the audited curvature and commutator identities: `continuation_coupled_rows/ODD_PARTIAL_RANK.md`, Sections 3–6, and `MIXED_MAP.md`.
