# Restricted core with dependent marked first factors

Independent mathematical continuation after the quadratic-tail result. This note proves an exact tensor-sector identity and a replacement for the former independent-first-factor hypothesis. No numerical rank extrapolation or Lean verification is asserted.

## 1. Definitions and an exact sector identity

Let complex vector spaces have fixed direct-sum decompositions

\[
A=A_0\oplus A_1,\quad B=B_0\oplus B_1,\quad C=C_0\oplus C_1,
\]

with support dimensions `(p,b,c)` and complementary dimensions `(alpha,beta,delta)`. Thus the ambient dimensions are
`a=p+alpha`, `b_full=b+beta`, `c_full=c+delta`.
Take k actual nonzero rank-one points

\[
P_i=x_i\otimes y_i\otimes z_i,
\qquad (x_i,y_i,z_i)\in A_0\times B_0\times C_0.
\]

The full tangent at one point is

\[
T_i=A\otimes y_i\otimes z_i+
x_i\otimes B\otimes z_i+
x_i\otimes y_i\otimes C.
\]

Let `T=sum_i T_i`. Let `T_0` denote the corresponding tangent sum when all three varying vectors are restricted to `A_0,B_0,C_0`. Write

\[
P_{BC}=\langle y_i\otimes z_i\rangle,\quad
P_{AC}=\langle x_i\otimes z_i\rangle,\quad
P_{AB}=\langle x_i\otimes y_i\rangle,
\]

and let their dimensions be `rho_BC,rho_AC,rho_AB`.

**Exact identity, valid at every marked tuple.**

\[
T=T_0\oplus(A_1\otimes P_{BC})
\oplus(B_1\otimes P_{AC})
\oplus(C_1\otimes P_{AB}),
\tag{1}
\]

where tensor factors in the last two terms are placed in their original order. The four terms lie in distinct tensor sectors. Consequently

\[
\boxed{\dim T=\dim T_0+
\alpha\rho_{BC}+\beta\rho_{AC}+\delta\rho_{AB}.}
\tag{2}
\]

Indeed expanding each of the three tangent arms using the direct sums gives exactly these four sectors. No tangent arm has nonzero components in two complementary factors simultaneously.

Put `D_0=p+b+c-2` and `D_full=a+b_full+c_full-2`. A nonzero rank-one tangent has dimensions `D_0` and `D_full` in the central and full spaces respectively. Thus the deficiency relative to the sum of individual tangent dimensions is exactly

\[
\boxed{kD_{\rm full}-\dim T
=\bigl(kD_0-\dim T_0\bigr)
+\alpha(k-\rho_{BC})+\beta(k-\rho_{AC})+\delta(k-\rho_{AB}).}
\tag{3}
\]

Every term on the right is nonnegative. Hence full expected tangent dimension `k D_full` is equivalent to central subabundant nondefectivity `dim T_0=kD_0`, together with independence of each pair-product list whose complementary dimension is positive. Independence of the individual first vectors is not a necessary condition.

For generic restricted factors, the pair-product ranks are exactly

\[
\rho_{BC}=\min(k,bc),\quad
\rho_{AC}=\min(k,pc),\quad
\rho_{AB}=\min(k,pb).
\tag{4}
\]

Each assertion has a coordinate-product witness. Their nonempty rank opens intersect on the irreducible product of factor spaces. The same intersection principle applies to any nonzero central tangent minor.

### A uniform elementary example beyond independent first factors

Set `p=2`, `b=c=k>=3`. Choose distinct scalars `t_i`, set
`x_i=(1,t_i)`, `y_i=e_i`, `z_i=e_i`. In the central tensor space, the diagonal long-coordinate cell `(i,i)` receives all of `A_0` from the first arm. Every off-diagonal cell `(i,j)` receives the two independent vectors `x_i,x_j` from the two long arms. Thus `T_0=A_0 tensor B_0 tensor C_0`, with dimension `2k^2=k(2+2k-2)`. All three pair-product lists have rank k. Equation (2) therefore gives the full expected tangent dimension in every ambient extension, even though `k>p`.

## 2. Exact conormal sectors and unavoidable capacity obstructions

Let `U_A=Ann(A_0)`, and define `U_B,U_C` similarly. The conormal contains every tensor sector with at least two unused factors. Its other components are the central conormal and the annihilators of the three pair-product spaces. In particular its dimension is

\[
\begin{aligned}
\dim K={}&pbc-\dim T_0
+\alpha(bc-\rho_{BC})+\beta(pc-\rho_{AC})+\delta(pb-\rho_{AB})\\
&+\alpha\beta c+\alpha\delta b+\beta\delta p+\alpha\beta\delta.
\end{aligned}
\tag{5}
\]

Combining (3) with the elementary central capacity bound yields

\[
\begin{aligned}
kD_{\rm full}-\dim T\ \ge\ 
&[kD_0-pbc]_+
+\alpha[k-bc]_+\\
&+\beta[k-pc]_++\delta[k-pb]_+.
\end{aligned}
\tag{6}
\]

Thus a large reserve is impossible if it leaves a central tensor space too small to support the requested marked tangents. Replacing first-vector independence by a parameter count alone would miss this obstruction.

For equal long support dimensions b and equal codimension gamma, put
`p=a-gamma`, `b=h-gamma`. A necessary condition for the old exact core value

\[
Z=ah^2-k(a+2h-2)
\tag{7}
\]

is

\[
k(p+2b-2)\le pb^2,\qquad k\le\min(pb,b^2).
\tag{8}
\]

These conditions are necessary for this restricted family, not for unrestricted tensor nondefectivity.

## 3. A constructive replacement using the exact pair theorem

The prior exact pair partial-tangent theorem is copied in
`sources/EXACT_PAIR_RECTANGULAR.md`. It applies to actual two-dimensional first-factor summands, with all outside points contributing their actual first-factor arms. For a square long core of dimension b, t own full points and `E=k-t` external first-arm evaluations, its generic local conormal is

\[
f_t=\begin{cases}
2[b^2-k]_+,&t=0,\\
[(b-1)^2-k+1]_+ + [b^2-k]_+,&t=1,\\
[2b^2-2k-2t(b-1)]_+,&2\le t\le b.
\end{cases}
\tag{9}
\]

The source proves (9) by coordinate normalization of the own marked points and an explicit ordered list of actual rank-one external evaluations. It also proves common-parameter simultaneity for arbitrary pair group sizes. No assumption of independently assignable external residual rows is used.

**Pair-core theorem.** Suppose p is a positive even integer, `b>=2`, and define

\[
T=\max\!\left(2,\left\lceil\frac{2k}{p}\right\rceil\right).
\]

If

\[
\boxed{T\le b,\qquad b^2-k\ge T(b-1),}
\tag{10}
\]

then generic k marked triples in support dimensions `(p,b,b)` have central tangent dimension
`k(p+2b-2)`. All three pair-product lists are independent. Consequently generic factors in ambient dimensions `(a,h,h)` with these supports have the exact full core conormal (7), without requiring `k<=p`.

**Proof.** Split `A_0` into `p/2` two-dimensional summands. Distribute the k points as evenly as possible: each summand has
`t_j in {floor(2k/p),ceil(2k/p)}` and `sum_j t_j=k`.
Use full tangent arms at every point. On a given summand its own long arms stay there, while all first arms, including those at other summands' points, restrict to that summand. Thus (9) applies with `E=k-t_j`.

For `t_j>=2`, (10) prevents the positive-part truncation in (9). For `t_j=0` it also prevents truncation. For `t_j=1`,

\[
(b-1)^2-k+1=(b^2-k)-2(b-1)\ge0
\]

because `T>=2`. Therefore every local conormal is exactly
`2b^2-2k-2t_j(b-1)`. Summing gives

\[
\frac p2(2b^2-2k)-2k(b-1)
=pb^2-k(p+2b-2).
\tag{11}
\]

All local maximal minors coexist on the same irreducible product of actual factors, as established in the pair theorem. This produces a central maximal-rank witness and hence a nonempty generic open in the unrestricted support parameter space.

Condition (10) gives `k<=b^2`. Also `k<=pT/2<=pb/2<=pb`. Thus the generic pair-product opens (4) are nonempty and intersect the central tangent open. Equation (2) proves the full-core conclusion. This argument remains valid when many marked first vectors are dependent; those dependencies were present in the displayed two-dimensional grouping. QED.

### Useful exact consequences for the two old strip regimes

Let a and gamma be positive odd integers, `a=2s+1`, and assume `0<gamma<h`, so `p=a-gamma` is positive and even.

For nu1, `h=s`, `k=(a+gamma)/4` and `a+gamma` must be divisible by four. Since `gamma<a/2`, `2k/p<3/2`, so T=2. The sufficient core condition is simply

\[
\boxed{b\ge2,\qquad k-1\le(b-1)^2,\qquad b=h-\gamma.}
\tag{12}
\]

This removes the former separate condition `a>=3gamma`. It does not remove the slice cost of the old three-slice-per-row detector construction.

For nu3, `h=s+1`, `k=(3a+gamma)/4` and `a congruent gamma mod4`. Here `2k/p<7/2`, so T is at most four. The exact criterion (10) is strongest; a convenient sufficient version is

\[
\boxed{b\ge4,\qquad b^2-k\ge4(b-1).}
\tag{13}
\]

Substituting `k=(7a+1-2b)/8`, this is

\[
8b^2-30b+31-7a\ge0,
\]

or, with the displayed b>=4 condition retained,

\[
b\ge\left\lceil\frac{15+\sqrt{56a-23}}8\right\rceil.
\tag{14}
\]

Thus the core itself allows reserves
`gamma=h-sqrt(7a/8)+O(1)` in nu3. This leading square-root boundary is optimal for this restricted core: if `b=O(sqrt(a))`, the necessary central capacity (8) has leading term `b^2>=7a/8+o(a)`. For nu1 the analogous sufficient condition (12) has leading boundary `b^2>=3a/8+o(a)`, also matching central capacity. These asymptotics concern the core dimension only; they do not assert that the actual head detectors exist throughout these ranges.

## 4. An alternative published sufficient condition

For general positive support dimensions, let `D_0=p+b+c-2`. Blomenhofer and Casarotti, *Nondefectivity of invariant secant varieties*, arXiv:2312.12335v2, Theorem 1.1(1), proves nondefectivity for ranks at most `dim(L)/dim(V)-dim(V)`. Applied to the Segre cone in `A_0 tensor B_0 tensor C_0`, whose dimension is `D_0`, it supplies the independent sufficient condition

\[
k\le\frac{pbc}{D_0}-D_0.
\tag{15}
\]

For support dimensions at least two, (15) implies `k<min(pb,pc,bc)`. The pair-product opens therefore intersect its central tangent open, and (2) transfers the conclusion to the full restricted core. This citation is an alternative to the constructive pair criterion, not an attribution of (1), (2), or the compressed detector construction to that paper.

Primary source: https://arxiv.org/html/2312.12335v2 , Theorem 1.1 and Corollary 3.5. The exact affine dimensions and the irreducible product-GL representation hypotheses agree with the application.

## 5. Separate codimensions and the limit of the old Borel confinement

The old shear argument confines a Borel-invariant d-plane to the fully unused sector only when the unused space in every factor has dimension at least d. This threshold cannot simply be dropped.

For example suppose `alpha<d<=a` and `beta,delta>=1`. The full conormal always contains

\[
A^*\otimes U_B\otimes U_C,
\]

because the two unused long covectors annihilate every marked long factor. Choose Borel-stable lines `beta_0 in U_B`, `chi_0 in U_C`. Let `f_1,...,f_(d-alpha)` be independent restrictions on `A_0`, extended to `A^*`. Then

\[
S=\bigl(U_A+\langle f_1,\ldots,f_{d-\alpha}\rangle\bigr)
\otimes\beta_0\otimes\chi_0
\tag{16}
\]

is a d-dimensional invariant subspace for the same pointwise-support shear/triangular group. Shears change each `f_i` only by an element of `U_A`, and triangular transformations preserve `U_A` and the two selected lines. Yet S is not contained in `U_A tensor U_B tensor U_C`. The same construction applies after permuting factors. It is an obstruction to the old confinement lemma, not a proof that S is bad for all actual head blocks.

In the unchanged width-two Borel architecture, reserving d directions in every long factor requires `d<=h-1` so that the actual mixed long factors can be nonzero. For nu3, `h=(a+1)/2`, while at a critical count `d(a+2m-2)>=a(a-2)^2`. Therefore even a hypothetical optimal detector within this unchanged confinement mechanism would require

\[
a+2m-2\ge\frac{2a(a-2)^2}{a-1}.
\tag{17}
\]

The leading width is still of order a squared. Removing independent first vectors alone cannot make this architecture cover widths of order a. A different classification of invariant residual subspaces, or a different block construction, is necessary for that regime.

## 6. Source and status distinction

Equation (1) and its consequences are direct linear algebra. The constructive improvement uses the pinned internal exact pair theorem copied in `sources/EXACT_PAIR_RECTANGULAR.md`. Equation (15) is a separately identified published theorem. Equation (16) is a direct invariant-plane counterexample to an overextended confinement statement. None of these observations alone proves the original Friedland parent. The companion compressed scalar-copy proof uses this core theorem to remove a real hypothesis of the previous construction.
