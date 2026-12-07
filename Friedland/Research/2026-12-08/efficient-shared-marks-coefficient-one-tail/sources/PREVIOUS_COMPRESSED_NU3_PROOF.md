# Compressed nu3 scalar copies: a = 3 gamma + 2 suffices

Independent derivation and audit of the parent's compressed construction. This is an arbitrary-dimension proof using actual marked factors, two fixed scalar gadgets, and the constructive dependent-first core theorem. The parameter gamma is a positive odd integer. No inference from a finite scan is made.

## 1. The statement

Let `a=2s+1`, `h=s+1`, and choose positive odd gamma with `a congruent gamma mod4`. Put

\[
k=(3a+\gamma)/4,\qquad p=a-\gamma,\qquad b=h-\gamma,
\qquad T=\max\!\left(2,\left\lceil\frac{2k}{p}\right\rceil\right).
\]

Assume

\[
\boxed{a\ge3\gamma+2,\quad s\ge\gamma+3,\quad
T\le b,\quad b^2-k\ge T(b-1).}
\tag{1}
\]

Reserve gamma covectors in every core factor and constrain all common mixed factors to their common kernels. Then there is one actual common mixed tuple with exact core conormal dimension

\[
Z=ah^2-k(a+2h-2),
\tag{2}
\]

such that every size-gamma lower ideal in the fixed unused-coordinate tensor basis has a full-rank actual one-block detector. The arbitrary-surplus Borel criterion and cross-head reconstruction from the prior proof therefore yield

\[
\boxed{\dim\operatorname{Conormal}_{\rm generic}
=[Z-\gamma q]_+\quad\text{at }m=h+2q,\ r=aq+k.}
\tag{3}
\]

As before, use at a critical point count requires
`0<=gamma*q-Z<a+2h-2+4q`. Formula (3) alone does not say that fixed k remains critical for all later q.

Useful sufficient first-axis starts, always retaining the congruence, are

| gamma | Sufficient a |
|---:|---:|
|1|a>=9|
|3|a>=15|
|5|a>=21|
|7|a>=27|
|9|a>=33|
|odd gamma>=11|a>=3 gamma+2|

These are sufficient ranges for this construction, not necessary ranges for nondefectivity.

## 2. The two fixed scalar gadgets

The inherited radial elimination has three homogeneous free variables per first slice in nu3: `v_i=p_i(star)`, `p_i(E)`, `q_i(E)`. For a mixed point with coordinates `x_i` and long factors `(y_0,y_1),(z_0,z_1)` on `(star,E)`, the four homogeneous rows at node t are

\[
(xz_0,xz_1,0),\quad(txz_0,txz_1,0),\quad
(t^{-3}xy_0,0,xy_1),\quad(t^{-1}xy_0,0,t^2xy_1).
\tag{4}
\]

After `v_i=t_i^3 w_i`, all coefficients are polynomial. The ordinary three-slice star gadget uses nodes `(1,2,3)`, one mark with first vector `(1,1,1)` and both long factors star. It acts only on the three star variables and has homogeneous matrix

\[
H_1=\begin{pmatrix}1&8&27\\1&16&81\\1&1&1\\1&4&9\end{pmatrix}.
\]

Its first three rows have determinant 170 and its integer left kernel is `mu=(-60,11,-36,85)`. For `alpha=(1,-1,0)`, the residual of a starred inhomogeneity `alpha_i t_i^n` is

\[
P_n^{(1)}=49-304\,2^n\ne0\quad(n\ge0).
\tag{5}
\]

The five-slice gadget uses four actual marks, nodes `(1,2,3,4,5)`, and `alpha=(1,1,1,1,-1)`. Its first and long factors, nonzero homogeneous minor `-42,859,404,288`, and exact integer left kernel are copied in `sources/FIVE_SLICE_SCALAR_GADGET.md`. Its normalized scalar residual is

\[
P_n^{(3)}=-19,289,421+77,157,684\,2^n
-104,399,496\,3^n-130,834,528\,4^n+522,204,375\,5^n>0
\quad(n\ge4).
\tag{6}
\]

The positivity follows because the last term dominates the absolute sum of the other four at n=4, by the positive margin `283,173,923,666`; the competing ratios to `5^n` decrease thereafter.

Both are actual scalar residuals of (4). Scaling every node in a gadget by rho, then changing variables by `v=rho^3 v'`, `p(E)=rho^3 p'(E)`, `q(E)=q'(E)`, multiplies its four row families by `(rho^3,rho^4,1,rho^2)`. Adjusting the left kernel inversely therefore changes the residual to exactly

\[
\rho^n P_n^{(\nu)}.
\tag{7}
\]

For the star-only gadget the same calculation omits the E variables; those are killed separately below.

## 3. The compressed homogeneous configuration

Start with one five-slice/four-mark nu3 gadget. Add gamma-1 disjoint ordinary three-slice/one-star-mark gadgets. Label the latter by `g=0,...,gamma-2`. On the three slices of such a gadget let

\[
\alpha^{(g)}=(1,-1,0),
\]

extended by zero elsewhere. Let `alpha^(*)` be the five-slice gadget's covector, also extended by zero.

Each triple still has six E variables. Add an E-pair mark on its first two slices: first vector `(1,1,0)` in that triple, and both long factors E. The first vector annihilates its alpha. Since gamma-1 is even, partition the third slices of the ordinary triples into pairs and place one more E-pair mark on each pair, with first vector the sum of its two coordinate vectors. Every alpha vanishes on these third coordinates, so these extra marks annihilate all component covectors too.

An E-pair mark at two distinct positive nodes u,v has four homogeneous equations

\[
p_u(E)+p_v(E)=0,\quad u p_u(E)+v p_v(E)=0,
\]
\[
q_u(E)+q_v(E)=0,\quad u^2 q_u(E)+v^2 q_v(E)=0.
\tag{8}
\]

This is an invertible four-by-four block, with determinant equal up to row ordering to `(v-u)(v^2-u^2)`. The E pairs are disjoint and cover every E variable of every ordinary triple. They do not meet the five-slice gadget.

These E-pair rows have zero inhomogeneous detector entries: their star components are zero, their pure E tails are zero, and the detector long covectors are ordinary reserved-coordinate covectors, annihilating E. Thus they kill the E variables without changing any ordinary triple's star residual (5). The old five-slice residual (6) is unchanged as well.

The base counts are

\[
a_0=5+3(\gamma-1)=3\gamma+2,
\]

\[
k_0=4+(\gamma-1)+(\gamma-1)+(\gamma-1)/2
=(5\gamma+3)/2,
\]

so `4k_0-3a_0=gamma`. The homogeneous matrix has rank `3a_0`; its full cokernel is the direct sum of the gamma-1 ordinary scalar rows and the one five-slice scalar row.

At this base tuple the mixed first span has dimension `4+2(gamma-1)=2gamma+2=a_0-gamma`: within a triple the star vector and the first-two-slice E vector span `ker(1,-1,0)`, while the cross-third-slice E vectors are dependent on these. In particular the construction really uses dependent mixed first vectors when gamma>1. There is no invocation of the former condition `k<=a-gamma`.

For `a=a_0+4v`, append v four-slice homogeneous padding gadgets: one star group-sum mark and two E-pair marks per group. Distinct positive nodes make each twelve-by-twelve homogeneous block invertible. Set all component alpha covectors to zero on these groups. Padding contributes no detector row and gives `k=k_0+3v`. The displayed padded first vectors need not span all of A0; this is immaterial because the exact-core rank open is imposed later.

## 4. One common choice of scales and covector bases

Scale ordinary triple g by

\[
\rho_g=6^g\quad(0\le g\le\gamma-2).
\]

Scale the five-slice gadget by a positive parameter R. Later R will be a single positive integer shared by every test ideal. Choose it larger than all ordinary nodes, and use distinct further positive nodes for padding. All node differences and all square differences in (8) are then nonzero.

For each `0<=i<gamma` set

\[
\alpha_i(R)=\sum_{g=0}^{\gamma-2}\rho_g^{\gamma i}\alpha^{(g)}
+R^{\gamma i}\alpha^{(*)}.
\tag{9}
\]

For R different from the rho_g, these covectors are independent: the coefficient matrix is an ordinary Vandermonde matrix in the distinct positive numbers `rho_g^gamma,R^gamma`. Their span is the fixed span of the component alpha covectors. Therefore their common kernel A0 is independent of R. All mixed first vectors annihilate every alpha_i(R).

Fix gamma reserved-coordinate covectors beta_j and chi_l in the two long cores. Both star and E lie in their common kernels B0,C0. All actual mixed factors belong to the fixed restricted parameter space `(A0 times B0 times C0)^k`.

## 5. Adaptive Ferrers assignment and the nonzero polynomial in R

Fix a lower ideal I of size gamma in the product of the three coordinate chains. Project to the last two indices to obtain a Ferrers diagram J, with row lengths lambda_j. Put

\[
e_j=\sum_{v<j}\lambda_v,\qquad d(j,l)=e_j+l.
\]

The d values run once through `0,...,|J|-1`, with `|J|<=gamma`. Give the fixed beta_j slot pure-tail power `t^(s+1+e_j)` and the fixed chi_l slot power `t^(4+l)`. Complete these assignments to permutations of all reserved powers `s+1,...,2s-1` in Y and `3,...,s+1` in Z. Stars keep powers `t^3,t`, and E tails remain zero.

The exact inherited divided-difference computation gives a star inhomogeneity

\[
c(e_j,4+l)\alpha_i t^{s+d(j,l)},\qquad
c(b,L)=\left\lfloor\frac{L+(b\bmod2)}2\right\rfloor-1\ge1.
\tag{10}
\]

Its polynomial degree is within the radial interpolation space because
`e_j+l+4<=gamma+3<=s`. The scalar identity and the legitimate fixed-basis interpretation of the coordinate permutations are fully proved in `sources/PREVIOUS_BOREL_AND_FERRERS_PROOF.md` and `sources/PREVIOUS_SCALED_COPY_PROOF.md`.

For a column `(i,j,l)` write `n=s+d(j,l)` and `w=gamma*i+d(j,l)`. Distinct columns have distinct w. The actual gamma-row detector matrix has ordinary rows

\[
M_{g,(i,j,l)}=
\rho_g^s\,c(e_j,4+l)P_n^{(1)}\rho_g^w,
\tag{11}
\]

and last row

\[
M_{*,(i,j,l)}=R^s c(e_j,4+l)P_n^{(3)}R^w.
\tag{12}
\]

Expand the determinant along its last row. It is

\[
\det M_I(R)=R^s\sum_{(i,j,l)\in I}
\epsilon_{i,j,l}\,c(e_j,4+l)P_n^{(3)}
C_{i,j,l}\,R^w,
\tag{13}
\]

where `C_(i,j,l)` is the corresponding minor of the ordinary rows and epsilon is its cofactor sign. Every such minor is nonzero. Indeed remove its nonzero row factors `rho_g^s` and column factors `c P_n^(1)`; the remaining matrix has rows `g=0,...,gamma-2` and entries `6^(g w)`, so it is the ordinary Vandermonde matrix on the remaining distinct numbers `6^w`.

Also every `P_n^(3)` is positive because `n>=s>=4`. Thus all coefficients in (13) are nonzero, and the powers w are distinct. In particular `det M_I(R)` is a nonzero polynomial, without relying on a numerical choice of R or on cancellation estimates. For gamma=1 the same proof reads with the empty cofactor equal to one.

There are only finitely many ideals of size gamma. Their nonzero determinant polynomials have finitely many roots in total. Hence there is one positive integer R, larger than all ordinary nodes, at which every determinant is nonzero. Fix it once. This fixes all named alpha_i and all component scales for the entire argument. The marked vectors themselves and the support A0 were already independent of R. Different ideals still use their permitted different pure-tail power assignments, with the same named covector bases and mixed factors.

This nonzero-polynomial argument is why one exceptional five-slice row can coexist with gamma-1 ordinary scalar rows. It does not assume that P1 and P3 are the same sequence or that their ratio is constant in n.

## 6. Exact core rank and one common mixed tuple

At the displayed tuple all detector minors are nonzero and the homogeneous map is injective. For each ideal, freeze the actual pure block just constructed. Its corresponding augmented minor is a nonzero polynomial in the fixed restricted mixed-factor parameters.

The pair-core theorem in `RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md`, under the last two hypotheses of (1), supplies a nonempty open of the same restricted factor space where the full mixed-core conormal is exactly (2). The support parameter space is irreducible. Intersect this core-rank open with all finitely many detector-minor opens. This gives one common mixed tuple with the exact core dimension and every ideal detector. Although the simple scalar formulas need not persist after this perturbation, their nonzero minors do persist; the actual maps and common factors remain unchanged in meaning.

The prior Borel fixed-plane criterion applies to this tuple. It concerns the complete intrinsic homogeneous-injectivity open of actual head blocks and the same pointwise-support shear/triangular group. Every universally bad gamma-plane would yield a lower-ideal fixed plane, excluded by the detectors. It follows that an actual block removes `min(gamma,dim S)` from every residual subspace S. Independent blocks sharing this tuple stack to the exact residual in (3). The old cross-head commutator opens coexist with these actual block minors, so this statement is for the original three-arm tangent map.

## 7. Exact small gates and all later dimensions

Because `a>=3gamma+2`, one has

\[
\frac{2k}{p}=\frac{3a+\gamma}{2(a-\gamma)}<\frac52,
\]

so T is at most three. At the base `a=3gamma+2`,

\[
b=(\gamma+3)/2,\quad k=(5\gamma+3)/2,
\]

and

\[
\boxed{b^2-k-3(b-1)=(\gamma^2-10\gamma-3)/4.}
\tag{14}
\]

This is nonnegative for every odd gamma>=11. Also `b>=3` and `s=(3gamma+1)/2>=gamma+3` for these gamma. Thus (1) holds at the base. Increasing a by four increases b by two and k by three; the expression `b^2-k-3(b-1)` increases by `4b-5>0`, while the degree condition improves. Therefore every later admissible a also works.

The remaining odd gamma give the following direct checks of the exact criterion at their stated starts:

| gamma | a | b | k | T | b^2-k | T(b-1) | s-(gamma+3) |
|---:|---:|---:|---:|---:|---:|---:|---:|
|1|9|4|7|2|9|6|0|
|3|15|5|12|2|13|8|1|
|5|21|6|17|3|19|15|2|
|7|27|7|22|3|27|18|3|
|9|33|8|27|3|37|21|4|

For gamma1 and gamma3 the ratio `2k/p` decreases with a, so T stays at most two and their core margins improve. For the other rows T stays at most three and the previous increment calculation applies. Padding exists because `a-(3gamma+2)` is a nonnegative multiple of four in every row and every later admissible a.

## 8. Scope and reproducibility

The two scalar gadgets are fixed exact integer/rational certificates. The E-pair and padding blocks are proved invertible symbolically. Equation (13) proves every ideal detector for arbitrary gamma; it is not a finite enumeration result. The new core-rank argument explicitly permits dependent first vectors. The full geometric Borel and cross-head steps are identified inherited paper-level results; no Lean kernel or original-parent acceptance is asserted.

This construction removes the old five-slice-per-surplus cost and the independent-first-factor core hypothesis simultaneously. It can improve the leading constant of the both-parity quadratic tail after the separate critical-ceiling and border arithmetic is checked. It does not itself establish every pre-tail format or the full Friedland conjecture.
