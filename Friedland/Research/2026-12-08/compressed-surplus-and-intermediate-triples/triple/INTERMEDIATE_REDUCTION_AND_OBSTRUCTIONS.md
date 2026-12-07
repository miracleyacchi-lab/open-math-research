# Intermediate triple overmarking: exact reduction and uniform obstructions

2026-12-08 JST. Research note by `literature_audit`. Work over C throughout. The assigned Friedland square parent remains open. No general maximal-rank interpolation theorem is asserted here.

## Results

Three uniform conclusions are proved below.

1. For `t<=min(c,2b-1)`, the t-full-tangent conormal in `3 x b x c` has an explicit direct-sum description. The missing intermediate case reduces to simultaneous three-vector evaluation on coupled matrix subspaces.
2. The generic-Grassmann argument used beyond `t=2b-1` cannot extend across the threshold: its span-map image has exact codimension `t(2b-t-1)`. Moreover, the proposed expected partial-corank formula is actually false in the intermediate range. A skew-symmetric sector explains the failures at `(b,c,t,E)=(3,4,4,1)` and `(3,5,4,3)`.
3. Even a complete, optimal partial triple theorem cannot make the existing pure-pair/triple allocation criterion settle every square format. For **every odd a>=13 at m=a^2**, the necessary allocation budget fails after either possible axis permutation. This is an infinite obstruction to that construction, not a counterexample to Friedland's conjecture.

## 1. Definitions and the exact intermediate reduction

Let `A=C^3`, `B=C^b`, `C=C^c`, with `2<=b<=c`. For t general marked products

\[
x_i\otimes y_i\otimes z_i,
\]

take their full tangent spaces. In addition take E general first-factor-only arms

\[
A\otimes\eta_e\otimes\zeta_e.
\]

Here a first-only arm has dimension three; it is not a full tangent space at an extra point. Denote the resulting conormal by `K(t,E)`.

Suppose

\[
1\le t\le\min(c,2b-1).
\]

The marked C vectors are independent, so put `z_i=e_i`. Define

\[
P=\langle x_i\otimes y_i:1\le i\le t\rangle
\subset A\otimes B,
\qquad L=P^\perp,
\]

\[
U_i=A\otimes y_i+x_i\otimes B,
\qquad L_i=(P+U_i)^\perp.
\]

For general marks,

\[
\dim P=t,\qquad \dim L=3b-t,
\qquad\dim L_i=d:=2b-t-1.
\tag{1}
\]

Indeed, the quotient of `A tensor B` by U_i identifies with

\[
(A/\langle x_i\rangle)\otimes(B/\langle y_i\rangle),
\]

of dimension `2(b-1)`. The t-1 other marked products can have independent images there. This is a nonempty open condition, and the finitely many label conditions intersect in the irreducible marked parameter space. Hence `P intersect U_i` is just the radial line and `dim(P+U_i)=b+t+1`.

Write a dual tensor as its c matrix columns `F_j in (A tensor B)*`. The C arms impose `F_j in L` for every j. The A and B arms at marked column i further impose `F_i in L_i`. Thus

\[
\boxed{
K(t,0)=\bigoplus_{i=1}^t L_i\otimes e_i^*
\;\oplus\;
L\otimes\langle e_{t+1}^*,\ldots,e_c^*\rangle.
}
\tag{2}
\]

In particular,

\[
\dim K(t,0)=td+(3b-t)(c-t)
=3bc-t(b+c+1).
\tag{3}
\]

Each added first-only arm is exactly the three-vector evaluation

\[
(F_j)_j\longmapsto\sum_{j=1}^c\zeta_{e,j}F_j(\eta_e)
\quad\text{in }A^*.
\tag{4}
\]

Equations (2)--(4) are an exact reduction of the missing intermediate range `b<t<2b-1`, provided `t<=c`. Proving the desired partial theorem would require a rank theorem for the evaluations (4). The spaces L_i are coupled through the same P and are not independently generic matrix subspaces.

## 2. Why the Grassmann dominance argument stops at 2b-1

Consider the span map from t ordered projective rank-one matrices to `Gr(t,A tensor B)`, on the open where their products are independent. The source has dimension `t(b+1)`, and the Grassmannian has dimension `t(3b-t)`.

At a general tuple in the range above, varying the i-th projective product gives the subspace `(U_i+P)/P` in the i-th column of `Hom(P,(A tensor B)/P)`. By `P intersect U_i=<x_i y_i>`, this subspace has dimension b+1. Distinct labels occupy independent columns, so the differential has rank `t(b+1)`. Therefore the image dimension is exactly this value, and its codimension is

\[
\boxed{t(3b-t)-t(b+1)=t(2b-t-1)=td.}
\tag{5}
\]

This codimension is positive throughout the intermediate range. Consequently L cannot be replaced by a general point of its ambient Grassmannian. At `t=2b-1`, d becomes zero and the dominance argument becomes available, in agreement with the concurrent overmarked proof. The marked-column residual in (2) measures precisely the same missing dimension.

## 3. A genuine skew-symmetric obstruction

Take b=3, t=4, and c>=4. Four general points of P^2 form a projective frame, so changes of the A and B bases identify the two marked frames. After rescaling, put `y_i=x_i`. The four marked C factors are independent and remain `e_i`.

Identify A and B with V=C^3. Write `[v]_x` for the skew-symmetric matrix representing cross product with v, under a chosen volume form. The matrix space L contains all of `wedge^2 V*`, and

\[
L_i=\langle[x_i]_x\rangle.
\]

The equality follows from (1), since `d=1`, and the displayed matrix annihilates both tangent arms at x_i and every symmetric marked product `x_j tensor x_j`.

In the unmarked columns L has dimension five and decomposes into its three-dimensional alternating part and a two-dimensional symmetric part. Thus `K(4,0)` contains the alternating sector

\[
K_{\rm alt}=
\bigoplus_{i=1}^4\langle[x_i]_x\rangle\otimes e_i^*
\;\oplus\;
(\wedge^2 V^*)\otimes
\langle e_5^*,\ldots,e_c^*\rangle,
\]

of dimension `4+3(c-4)=3c-8`. On this sector any arm evaluation is a skew matrix applied to eta. Its output lies in `eta^perp`, which is two-dimensional. Therefore every E-arm evaluation has rank at most 2E on this sector. Together with the ordinary three-per-arm dimension bound, this proves

\[
\boxed{
\dim K(4,E)\ge
\max\{0,\ 5c-16-3E,\ 3c-8-2E\}.
}
\tag{6}
\]

In particular:

| b | c | t | E | Naive corank | Proved actual corank |
|---:|---:|---:|---:|---:|---:|
|3|4|4|1|1|2|
|3|5|4|3|0|1|

Here the exact actual values follow from the explicit witnesses below. These failures lie inside `b<t<2b-1`, and neither is the square odd-Strassen exception. Excluding only `(3,odd,odd)` would therefore not repair a universal partial-tangent statement.

### Exact witnesses for c=4 and c=5

Take

\[
x_1=e_1,\quad x_2=e_2,\quad x_3=e_3,
\quad x_4=e_1+e_2+e_3.
\]

For c=4 the conormal consists of four scalars multiplying `[x_i]_x` in column i. One general evaluation has rank exactly two: the vectors `[x_i]_x eta` span `eta^perp`. Two evaluations can kill everything. Use `eta_1=e_1, zeta_1=e_2+e_3`, then `eta_2=e_2, zeta_2=e_1+e_4`. The first kills the second and third scalars; the second kills the first and fourth. Hence the exact coranks for E=0,1,2 are 4,2,0, and remain zero thereafter.

For c=5 write the last matrix as `[v]_x+S`, where S is symmetric, has zero diagonal, and its three off-diagonal entries sum to zero. Use

\[
\eta_1=e_1+e_2,\quad\eta_2=e_2+e_3,
\quad\eta_3=e_1+e_3,
\qquad \zeta_i=e_i+e_5.
\]

Taking the scalar product of each evaluation with its eta gives the three off-diagonal entries of S; thus S=0. The remaining equations are

\[
(v+\lambda_i e_i)\mathbin{\times}\eta_i=0
\quad(i=1,2,3).
\]

They force respectively `v_3=0`, `v_1=0`, and `v_2=0`, then all three lambda_i vanish. Only lambda_4 remains, proving corank one. The first two evaluations have rank six: they kill both symmetric variables, impose four independent alternating equations, and leave three parameters. A fourth evaluation with `zeta=e_4` and eta not parallel to x_4 kills the last scalar. Thus the exact generic coranks for E=0,1,2,3,4 are `9,6,3,1,0`, and remain zero thereafter.

These are characteristic-zero explicit witnesses and a structural upper bound on evaluation rank; the conclusion does not depend on random finite-field failures.

## 4. A uniform obstruction to pure-pair/triple allocation

This section concerns the following construction architecture. Split one tensor axis of dimension n into groups of dimensions two and three. A group of dimension d receives t_d full points, and every other global point contributes only its first-factor arm to that group. To make that group span, an unavoidable dimension condition is

\[
dbc\le t_d(d+b+c-2)+d(r-t_d),
\]

or

\[
\boxed{t_d\ge\left\lceil
\frac{d(bc-r)}{b+c-2}\right\rceil.}
\tag{7}
\]

If there are p pairs and q triples, `2p+3q=n`, their required full points must satisfy `sum t_d<=r`. Formula (7) is necessary even if every partial map is nondefective. It applies to unequal allocations as well, since each group has the same minimum for its dimension.

**Theorem.** For every odd integer a>=13, set m=a^2 and

\[
D=2a^2+a-2,\qquad
r_0=\frac{a^5}{D},\qquad r=\lceil r_0\rceil.
\]

No pure-pair/triple allocation satisfying (7) exists for `a x m x m`, after any axis permutation.

**Proof.** Write `r=r_0+epsilon`, with `0<=epsilon<1`. There are only two distinct choices of split axis.

**Split the a-axis.** Here b=c=m. Put

\[
T=a^2-\frac{a-3}{2}\in\mathbf Z,
\qquad
\delta=\frac{(a-1)(a+6)}{2D}.
\]

For `v=(m^2-r)/(2m-2)`, direct algebra gives

\[
2v=T-\delta-\frac{\epsilon}{a^2-1}.
\tag{8}
\]

For a>=13,

\[
0<\delta+\frac1{a^2-1}<\frac13.
\tag{9}
\]

One proof of the upper inequality is to put it over its positive denominator; its numerator is

\[
a^4-13a^3+a^2+7a-2.
\]

Writing `a=13+x` gives `x^4+39x^3+508x^2+2230x+258`, which is positive for x>=0. Equation (8) then implies `ceil(2v)=T` and `ceil(3v)>=3T/2`, regardless of the parity of T. Hence every allocation needs at least

\[
pT+q(3T/2)=aT/2
\]

full points. But

\[
\frac{aT}{2}-r_0=\frac{a\delta}{2}>\frac a8>1,
\]

because `delta>1/4`. Thus the allocation requires more than r points.

**Split an m-axis.** Here the other dimensions are b=a and c=m. Put

\[
u=\frac{am-r}{a+m-2}
=\frac{a^3}{D}-\frac\epsilon{a^2+a-2}.
\]

Since

\[
\frac{2a^3}{D}-(a-1)=\frac{a^2+3a-2}{D}>\frac12,
\qquad \frac2{a^2+a-2}<\frac12,
\]

we have `2u>a-1`. Therefore every pair needs at least a points and every triple at least `(3a-1)/2` points. Using `q<=m/3`, every allocation requires at least

\[
pa+q\frac{3a-1}{2}
=\frac{am-q}{2}
\ge\frac{am}{2}-\frac m6.
\]

The gap from r_0 is

\[
\frac{am}{2}-\frac m6-r_0
=\frac{a^2(a^2-7a+2)}{6D}>1.
\]

The final inequality follows by subtracting one: the numerator becomes

\[
(a^2-9a+6)(a^2+2a+2)>0
\quad(a\ge13).
\]

Again the minimum exceeds r. Both possible axis choices fail. This proves the theorem.

The conclusion concerns this blockwise allocation architecture, including proofs that discard unused cross-group long arms. It does not exclude constructions with shared mixed points and simultaneous residual interactions. In particular it does not obstruct the new compressed-surplus construction.

## 5. Relevant primary-source checks

[Abo--Ottaviani--Peterson, *Induction for secant varieties of Segre varieties*, arXiv:math/0607191](https://arxiv.org/pdf/math/0607191), Definition 3.2, uses exactly the full-tangent plus partial-arm notation relevant here. Its Theorems 3.4 and 3.5 require matching abundance in their child statements; they do not assert universal expected partial rank. The proof of Lemma 3.15 explicitly identifies the failure of `T(2,2,3;4;0,1,0)`. Swapping the equal three-dimensional factors gives the c=4 failure above. Proposition 4.10 also gives the ordinary `3 x 4 x 4`, five-point tangent defect. Its four-dimensional conormal leaves at least one dimension after a single first-only arm, despite a zero naive partial count.

[Ottaviani, *Symplectic bundles on the plane, secant varieties and Luroth quartics revisited*, arXiv:math/0702151](https://arxiv.org/pdf/math/0702151), Theorem 3.2 and Remark 3.3, gives the exterior-flattening formulation of Strassen's odd-square defect and identifies its critical secant as a hypersurface. For odd n>=3 and `t=(3n-1)/2`, the generic full-tangent conormal in `3 x n x n` is therefore one-dimensional. One general first-only arm kills that line: a nonzero dual tensor cannot vanish at every product in the other two factors. Thus in this particular t>c family the partial corank is one at E=0 and zero for E>=1. This does not classify all t>c cases.

The two primary sources confirm that partial-tangent exceptions are broader than the generic-rank exception excluded from the Friedland parent. No primary-source theorem found in this targeted check supplies the missing universal interpolation for (4). A complete exception list for arbitrary b,c,t,E is not claimed.

## 6. Diagnostic scope

`diagnose_intermediate.py` and `intermediate_diagnostics.json` record small exact modular controls used to test the candidate formula. They revealed the first skew defect and support, but do not prove, maximal rank in the other sampled cases. The structural reduction, skew-sector bound, explicit witnesses, and infinite allocation obstruction above are the mathematical conclusions. The unrecorded follow-up controls at b=3,c=4 through7 were superseded by the explicit c=4 and c=5 proofs and are not needed as evidence.
