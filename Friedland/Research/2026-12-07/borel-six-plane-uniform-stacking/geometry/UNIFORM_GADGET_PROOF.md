# Two finite actual Schur gadgets valid at every later exponent

2026-12-07 JST. Exact integer certificates with an independent standard-library checker. This note supplies the six-plane detector input to the separate Borel argument. It proves a uniform family of actual determinant witnesses, not a finite-rank extrapolation. The Borel transfer and the global tangent reconstruction remain separately identified mathematical inputs.

## 1. The two parameter families and the finite bases

The first family is

\[
a=4u+1,\quad h=s=2u,\quad k=u+1,\quad \nu=1,
\qquad u\ge3.
\]

Its base uses thirteen pure first slices and four mixed marks. The second is

\[
a=4u+3,\quad h=s+1=2u+2,\quad k=3u+3,\quad \nu=3,
\qquad u\ge3,
\]

whose base uses fifteen first slices and twelve mixed marks. Both have surplus `4k-a nu=3`.

The exact bases are `nu1_uniform_gadget.json` and `nu3_uniform_gadget.json`. They retain the integer first-factor mark matrix `X`, three independent covectors as columns of `A`, all mark long factors, the homogeneous strip matrix `H`, the inhomogeneous selector `Q`, an integer left-kernel basis `L`, and `B=LQ`. The identities `X^T A=0` and `LH=0` are verified over the integers. No approximate singular values occur.

## 2. An explicit divided-difference functional

Let `D_t X^n=(X^n-t^n)/(X-t)`, with `t>0`, and `s>=6`. On polynomials of degree at most `2s-1`, the odd-border functional has the following exact values:

\[
\ell_t(1)=1,\qquad \ell_t(X)=-t,
\]
\[
\ell_t(X^n)=0\quad(2\le n\le s),
\qquad
\ell_t(X^n)=(-1)^{n-s-1}t^n\quad(s+1\le n\le2s-1).
\]

These formulas follow directly from the annihilated columns

\[
X+t,\quad D_tX^n\ (3\le n\le s+1),\quad
(X+t)D_tX^n\ (s+1\le n\le2s-1).
\]

Indeed `D_tX^(n+1)=X^n+t D_tX^n` kills degrees2 through s, and
`(X+t)D_tX^(n+1)=X^(n+1)+tX^n+t(X+t)D_tX^n`
gives the alternating recurrence above s. The first of those high-degree values is `ell_t(X^(s+1))=t^(s+1)`.

It follows by multiplying the two finite geometric sums that

\[
\ell_t(D_tX^{s+1+j}D_tX^l)
=c(j,l)t^{s+j+l-1},
\]

for the five required pairs,

\[
c(0,4)=c(1,4)=c(2,4)=c(0,5)=1,\qquad c(0,6)=2.
\]

All products have degree at most `2s-1`, since every required pair satisfies `j+l<=6<=s`. More explicitly the two low-degree coefficients contribute `1-2=-1`. The alternating high-degree coefficient sums are respectively `3-2+1`, `4-3+2-1`, `4-4+3-2+1`, `4-3+2-1`, and `5-4+3-2+1`, giving exactly the displayed constants.

For a core tensor with first values `alpha_i` and long covectors selecting `Y` exponent `s+1+j` and `Z` exponent `l`, the exact radial compatibility equation therefore reads

\[
q_i(\mathrm{star})=t_i^{-3}p_i(\mathrm{star})
+c(j,l)\alpha_i t_i^{s+j+l-4}.
\]

The core-tail corrections in the mixed head equations vanish at this specialization because the mixed long factors are supported only on star (and, for nu3, the extra E coordinate), while both detector covectors are reserved-coordinate covectors. They have not been discarded from the general equations.

## 3. The literal homogeneous and inhomogeneous matrices

Write the actual mixed factors as columns `X_i,l` in the first space and as `(y_lS,y_lE)`, `(z_lS,z_lE)` on `(star,E)` in the long spaces. In the nu1 case only star is present and both its coefficients are one.

Set `p_i(star)=t_i^3 w_i` to clear denominators. For each mark l, the four actual mixed head rows have homogeneous coefficients

\[
\begin{array}{c|ccc}
&w_i&p_i(E)&q_i(E)\\ \hline
1&X_{il}z_{lS}t_i^3&X_{il}z_{lE}&0\\
2&X_{il}z_{lS}t_i^4&X_{il}z_{lE}t_i&0\\
3&X_{il}y_{lS}&0&X_{il}y_{lE}\\
4&X_{il}y_{lS}t_i^2&0&X_{il}y_{lE}t_i^2.
\end{array}
\]

Delete the two E columns per slice in the nu1 case. The inhomogeneous vector from `alpha_i t_i^s` has coefficients `X_il y_lS` in row3 and `X_il y_lS t_i^2` in row4; rows1 and2 are zero. This defines `Q`.

The base nu1 homogeneous matrix is16 by13, of rank13. The nu3 one is48 by45, of rank45. Integer matrices `L` of row rank3 satisfy `LH=0`, so they give the full compatibility equations. Thus the actual detector for a first covector alpha is

\[
B\operatorname{diag}(t_i^s)\alpha,\qquad B=LQ.
\]

Both rank assertions were independently checked modulo1009 and1013, hence over the rationals. The integer kernel identities and the exact formula for B were checked without modular reduction.

## 4. Four determinant families cover the six planes

Let `alpha_0,alpha_1,alpha_2` be the three columns of A. Let beta_0,beta_1,beta_2 select Y exponents `s+1,s+2,s+3`, and let chi_0,chi_1,chi_2 select Z exponents `4,6,5`, in that order. All these detector factors annihilate the corresponding common marked-factor subspaces.

For `T=diag(t_i)`, the four matrices of first-coordinate inputs are

\[
M_{AA}=[\alpha_0,\alpha_1,\alpha_2],\qquad
M_{BB}=[\alpha_0,T\alpha_0,T^2\alpha_0],
\]
\[
M_{AB}=[\alpha_0,\alpha_1,T\alpha_0],\qquad
M_{AC}=[\alpha_0,\alpha_1,T^2\alpha_0].
\]

For each matrix M the certificate proves

\[
\det\bigl(B\operatorname{diag}(t_i^s)M\bigr)\ne0
\]

at every integer `s>=6` for nu1 and every integer `s>=7` for nu3.

The six coordinate three-planes have patterns AA,BB,CC,AB,AC,BC. AA,BB,AB are precisely the first three relevant determinants above. CC differs from BB by the permutation of its last two columns and a factor2. AC differs from the displayed AC determinant by a factor2. BC differs from BB by a factor2. Hence all six are nonzero. They are actual three-column augmented-strip minors, not arbitrary matrices inserted in place of shared factors.

## 5. Why the exponent statements are infinite proofs

Cauchy--Binet writes each determinant exactly as

\[
D_M(s)=\sum_{I,\ |I|=3}
\det(B_I)\det(M_I)\left(\prod_{i\in I}t_i\right)^s
=\sum_P c_P P^s.
\]

Terms with the same positive integer base P are collected before checking. All coefficients are exact integers. The largest base is1716=`11*12*13` for nu1 and2730=`13*14*15` for nu3; its coefficient is nonzero.

For each family an exact integer cutoff s0 satisfies

\[
|c_{P_*}|P_*^{s_0}>
\sum_{P<P_*}|c_P|P^{s_0}.
\]

Dividing by `P_*^s`, every term `(P/P_*)^s` decreases with s. Therefore the strict inequality holds at every `s>=s0`, proving nonvanishing throughout that infinite range.

| Family | Nu1 terms | Nu1 domination from | Nu3 terms | Nu3 domination from |
|---|---:|---:|---:|---:|
|AA|30|6|220|7|
|BB|32|6|238|14|
|AB|32|6|234|15|
|AC|32|6|236|15|

The 23 earlier nu3 integer evaluations (BB at7..13 and AB/AC at7..14) are each nonzero by exact integer computation. No earlier exponent is required for nu1. Direct determinants of the actual3 by3 matrices at the initial exponent, cutoff, and cutoff+1 independently match their exponential expansions. These finite checks discharge explicit finite arithmetic conditions in the displayed infinite domination argument; they are not used as empirical evidence for an unproved continuation.

## 6. Padding preserves actual factors and determinants

For nu1 append `u-3` disjoint groups of four new pure first slices and one star-supported mark per group. The added mark first vector is the sum of its four first-coordinate units. On each group the four homogeneous columns `(t^3,t^4,1,t^2)` are independent at four distinct positive nodes: a nonzero degree-at-most4 polynomial with zero linear coefficient cannot have four distinct positive roots. The three alpha covectors are extended by zero, so the added block has no inhomogeneous detector terms.

For nu3 append `u-3` disjoint groups of four pure slices with three marks per group: a star mark on the group sum and two E marks on the disjoint pairs. The star equations kill the four star strip variables; the two pairs then kill the eight E variables using distinct first and second head slopes. Each added12 by12 homogeneous block is invertible and has no detector inhomogeneity.

Thus all added homogeneous blocks can be eliminated without changing the original3 by3 detector determinants. The base nodes1..13 or1..15 remain unchanged; padded nodes are further distinct positive integers. The monomial tails use the current s, so the exponent result above supplies the required witness for every u in the stated ranges. The actual marks and factors agree across all parts of each block.

The common marked-factor constraints retain three unused covectors in each factor. The exact-core-dimension open can coexist with these witnesses when `k<=a-3` and `k-1<=(h-4)^2`, which hold for both families at every `u>=3`. Proving the generic-core open and using the six-plane witnesses to obtain simultaneous rank on every residual three-plane belong to the separate Borel argument; this note supplies its explicit nonzero minors uniformly.

## 7. Independent acceptance and reproduction

The producer uses SymPy only to discover integer kernel bases. `verify_uniform_gadgets.py` uses only the Python standard library and imports no producer routine. It reconstructs every H and Q entry from the actual factors; verifies `LH=0`, `B=LQ`, `X^TA=0`; proves H,L,X,A have the required ranks at both primes; recomputes every grouped Cauchy--Binet coefficient using an independent determinant formula; and checks every finite value and infinite-tail inequality.

```sh
python verify_uniform_gadgets.py
```

The output must accept nu1 ranks `(H,L,X,A)=(13,3,4,3)` and nu3 ranks `(45,3,12,3)` at both primes, with the cutoff table above. Full exact certificates and concise results are saved. No dense global Jacobian, geometric Lean theorem, official submission, or completed original conjecture is claimed by this gadget note.

An initial structured nu3 attempt using `U=I+J` gave homogeneous rank41 instead of45 and was rejected. A dense small-integer U produced the accepted gadget on its first trial. This failed specialization is not a generic rank obstruction.
