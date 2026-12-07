# Adaptive Borel detectors and a quadratic square-format tail

2026-12-07 JST. Research proof with independent mathematical audits and exact finite controls. This is not a Lean kernel verification, an accepted submission of the assigned parent, or a claim of literature priority.

## 1. Target, conventions, and conclusion

Work over C. For positive dimensions a,m and a nonnegative integer r, `Spans(a,m,r)` means that there exist actual triples `(x_t,y_t,z_t)` in `C^a x C^m x C^m` such that the linear tangent map

\[
(u_t,v_t,w_t)_t\longmapsto
\sum_{t=1}^r(u_t\otimes y_t\otimes z_t+
x_t\otimes v_t\otimes z_t+x_t\otimes y_t\otimes w_t)
\tag{1}
\]

is onto `C^a tensor C^m tensor C^m`. Its conormal is the annihilator of its image in the dual tensor space. Conormal dimension zero means surjectivity. It is not the dimension of the kernel of the parameter derivative.

Set

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

**Theorem A.** For every odd `a>=13` and every integer `m>=3a^2`, `Spans(a,m,R_a(m))` holds. In fact the following sharper sufficient start is proved. For odd `a>=13`, `a!=15`, put

\[
s=(a-1)/2,\quad C=a(a-2)^2,\quad
G=a-4\lceil a/5\rceil,\quad\tau=G+2,
\]

\[
\boxed{L(a)=s+2\left\lceil
\frac{C-\tau(2a-3)}{4\tau}\right\rceil.}
\tag{2}
\]

Then the same span statement holds for every `m>=L(a)`, of either parity. At `a=15` it holds for every `m>=416`. These starts are sufficient, not claims of the first nondefective width. Existing project results already cover many smaller widths and some entire small first-axis families.

The exact function (2) satisfies

\[
L(a)=\frac52a^2+O(a),\qquad L(a)<3a^2\quad(a\ge17).
\tag{3}
\]

At a13, L=258<507; at a15,416<675. Thus the concise statement of Theorem A follows without importing a separate complete a13 result.

**Assigned parent.** The target remains `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`, whose exact statement is copied in `sources/ASSIGNED_PARENT_CONTEXT.lean`. Its quantifiers demand fixed bounded integer x,y,z before arbitrary T. Section 8 below transfers the span witnesses to those quantifiers. The still-unbounded region below the sufficient starts is not closed by this theorem. No unaccepted child reduction replaces the assigned parent.

## 2. Actual extended-core equations

Use a common h-dimensional core in each long factor and q separate two-dimensional head blocks. In each head block place a actual pure points with a first-factor basis, and place k actual shared points in the core. Then

\[
m=h+2q,\quad r=aq+k,\quad
\nu=2h-a+2,\quad\gamma=4k-a\nu.
\]

For the detector specialization, write a pure point in its pure first basis as `(e_i,(1,t_i,Y_i),(1,t_i^2,Z_i))`. For a scalar core bilinear form F_i, the remaining strip variables are linear forms p_i and q_i on the two long cores, and a scalar c_i. The exact specialized radial equations are

\[
p_i\left(\frac{Z_j-Z_i}{t_j^2-t_i^2}\right)+
q_i\left(\frac{Y_j-Y_i}{t_j-t_i}\right)+c_i
=-F_i\left(\frac{Y_j-Y_i}{t_j-t_i},
\frac{Z_j-Z_i}{t_j^2-t_i^2}\right),\ j\ne i.
\tag{4}
\]

For a mixed point with first coordinates xi_i and long core vectors y,z, the four mixed-head equations are

\[
\sum_i\xi_i p_i(z)=0,\quad
\sum_i\xi_i[t_i p_i(z)+F_i(Y_i,z)]=0,
\]
\[
\sum_i\xi_i q_i(y)=0,\quad
\sum_i\xi_i[t_i^2q_i(y)+F_i(y,Z_i)]=0.
\tag{5}
\]

Both core-tail corrections are retained. They vanish on the particular reserved-coordinate detectors below because their covectors annihilate the displayed star/E mixed vectors. Equations (4)–(5) display the detector specialization only: the intrinsic block family used for the Borel argument and common-open gluing permits arbitrary pure first bases and independent second head slopes. Its general equations are in the pinned source below. Consequently no restriction to one monomial chart is imposed on the cross-head nonvanishing argument.

The derivation and the reconstruction of cross-head entries are in the pinned `sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`. Cross-head coefficients are invertible on the nonempty opens `det[T_b,S_c]!=0`. Tails affect their right sides, not those coefficient matrices. These opens coexist with any nonzero stack minor on the irreducible product of unrestricted pure-block parameters. Thus the final count is for the original map (1).

## 3. Arbitrary-surplus theorem and exact core conditions

Write `a=2s+1`. The following two regimes are proved.

| Regime | h | k | Sufficient conditions on positive odd gamma |
|---|---:|---:|---|
| nu1 | s | (a+gamma)/4 | a+gamma divisible by4; a>=3gamma; s>=gamma+3; k-1<=(s-gamma-1)^2 |
| nu3 | s+1 | (3a+gamma)/4 | a congruent gamma mod4; a>=5gamma; s>=gamma+3; k-1<=(s-gamma)^2 |

In both regimes,

\[
Z=a(h^2-k)-2k(h-1),
\qquad\boxed{\dim\operatorname{Conormal}_{\rm generic}=[Z-\gamma q]_+.}
\tag{6}
\]

The nu3 conditions simplify to `a>=5gamma` and the congruence for every odd gamma>=3; gamma1 works at a>=9. The nu1 conditions hold at gamma1,a>=11; gamma3,a>=13; gamma5,a>=19; gamma7,a>=25; and at all odd gamma>=9,a>=3gamma, always retaining the congruence. They are sufficient ranges, not necessity claims.

To retain the exact core dimension, fix codimension-gamma subspaces A0,B0,C0 and put all mixed factors in them. The hypotheses ensure

\[
k\le a-\gamma,\qquad k-1\le(h-\gamma-1)^2.
\tag{7}
\]

Independent mixed first vectors exist. For each marked product, the other k-1 products can be independent in `(B0/<y>) tensor (C0/<z>)`, of dimension `(h-gamma-1)^2`. The finitely many rank opens intersect. The marked product span then has dimension k and meets each full matrix tangent only in its radial line. In the independent first-factor slices, this gives exactly Z. Independence of all mixed long-factor vectors is not assumed.

The detailed construction proving (6), including its small boundary conditions, is in `geometry/ARBITRARY_SURPLUS_SCALED_COPY_PROOF.md`; the independent fixed-point and common-mark audit is in `literature/ADAPTIVE_IDEAL_BOREL_AUDIT.md`. The essential new steps are given next.

## 4. Scalar gadget, scaling, and adaptive coordinates

Reserve s-1 ordinary coordinates, a star coordinate and, in nu3, an E coordinate. Put the complete Y power list `s+1,...,2s-1` and Z power list `3,...,s+1` into the reserved slots, in an order that may depend on the test. Stars have tails t^3 and t, respectively; E tails are zero.

The a-1 radial rows in each slice leave nu free variables. Their annihilating functional ell on degree at most2s-1 polynomials has values

\[
\ell(1)=1,\quad\ell(X)=-t,\quad\ell(X^j)=0\ (2\le j\le s),
\quad\ell(X^j)=(-1)^{j-s-1}t^j\ (s+1\le j\le2s-1).
\]

Define `D_t f(X)=(f(X)-f(t))/(X-t)`. If beta selects Y power s+1+b and chi selects Z power l, with `b>=0,l>=4,b+l<=s`, direct coefficient summation gives

\[
\ell(D_tX^{s+1+b}D_tX^l)
=c(b,l)t^{s+b+l-1},\quad
c(b,l)=\left\lfloor\frac{l+(b\bmod2)}2\right\rfloor-1\ge1.
\tag{8}
\]

Consequently a core tensor alpha beta chi changes the free-star relation by

\[
q_i(*)=t_i^{-3}p_i(*)+c(b,l)\alpha_i t_i^{s+b+l-4}.
\tag{9}
\]

For nu1, a fixed three-slice/one-mark gadget at nodes1,2,3 has an integer 4-by3 homogeneous matrix of rank3, minor170, left kernel `(-60,11,-36,85)`, and first covector `(1,-1,0)`. Its detector on exponent n is

\[
P_n^{(1)}=49-304\,2^n\ne0\quad(n\ge0).
\]

For nu3, the prior fixed five-slice/four-mark gadget has a 16-by15 homogeneous matrix with nonzero integer minor -42,859,404,288. Its exact normalized detector is

\[
P_n^{(3)}=-19,289,421+77,157,684\,2^n-104,399,496\,3^n
-130,834,528\,4^n+522,204,375\,5^n>0\quad(n\ge4).
\tag{10}
\]

The last positive term dominates the sum of the absolute other terms at n=4 by283,173,923,666, and the ratios to5^n decrease thereafter. The full small factors and left kernel are recorded in the geometry proof and independently reconstructed by the root verifier.

Make gamma disjoint copies with scales rho_g=6^g. Scaling all nodes of one copy by rho gives row factors `(rho^3,rho^4,1,rho^2)` after scaling its star and p(E) variables by rho^3. The corresponding normalized residual on exponent n is exactly `rho^n P_n`. Append four-slice square homogeneous gadgets to reach a: one mark per group in nu1, three in nu3. Padding contributes no surplus.

Fix the first covectors

\[
\alpha_i=\sum_{g=0}^{\gamma-1}\rho_g^{\gamma i}\alpha^{(g)},\quad0\le i<\gamma.
\tag{11}
\]

They are independent and all mixed first factors annihilate them. Fix gamma reserved coordinate covectors beta_j,chi_l as well. These covectors, their common kernels, and the marked factors will remain fixed.

For one lower ideal I of gamma triples `(i,j,l)`, its projection onto `(j,l)` is a Ferrers diagram J. Write its row lengths lambda_j and put `e_j=sum_{v<j}lambda_v`. Assign Y power s+1+e_j to the FIXED beta_j slot and Z power4+l to the FIXED chi_l slot. The numbers `d=e_j+l` on J are precisely0,...,|J|-1, and |J|<=gamma. The assignments extend to permutations of the complete reserved power lists; star and E stay fixed. Only pure-tail coordinate values change between test ideals.

The gamma-by-gamma actual detector has entries

\[
M_{g,(i,j,l)}=\rho_g^s\,c(e_j,4+l)P_{s+d}^{(\nu)}\rho_g^{\gamma i+d}.
\tag{12}
\]

All weights `w=gamma i+d` are distinct. Order columns by increasing w. Removing nonzero row and column factors leaves an ordinary Vandermonde matrix in the distinct integers6^w. Hence

\[
\det M=6^{s\gamma(\gamma-1)/2}
\prod_{(i,j,l)\in I}c(e_j,4+l)P_{s+d}^{(\nu)}
\prod_{w<w'}(6^{w'}-6^w)\ne0.
\tag{13}
\]

The degree condition is `e_j+l+4<=gamma+3<=s`. This linear condition is the improvement over a single fixed assignment for all ideals. There are finitely many ideals for each gamma; no enumeration is needed for (13).

## 5. Why these detectors prove simultaneous block rank

Fix the actual mixed marks P. On the intrinsic homogeneous-injectivity open, a pure block gives a Schur map from K(P) to a gamma-dimensional cokernel. Consider the closed locus in `Gr(gamma,K(P))` of subspaces on which every admissible block has rank at most gamma-1. It is projective.

The product group of shears fixing A0,B0,C0 pointwise and triangular actions on their complements is smooth, connected and solvable. It fixes all mixed marks and preserves the full actual block family. Thus it preserves the bad locus. Borel fixed point would supply a group-invariant gamma-plane if this locus were nonempty.

Such a plane must lie in `Ann(A0) tensor Ann(B0) tensor Ann(C0)`. Otherwise a nonzero contraction on a support vector, combined with the gamma independent shear covectors, generates gamma independent vectors vanishing on that support, in addition to the original vector. This contradicts dimension gamma. The diagonal torus makes the plane coordinate, and the triangular subgroup makes its coordinate set a lower ideal of size gamma. Equation (13) excludes every such plane. Therefore the bad locus is empty.

The marks can be chosen in common with their exact-core-rank condition. For each ideal, freeze its constructed pure block and take a nonzero augmented minor as a polynomial in the SAME restricted mark parameters. Every such polynomial is nonzero at the displayed star/E mark tuple. Their finite intersection with the generic core open is nonempty. Thus a single mark tuple has all the necessary detectors; different final blocks never acquire independently chosen mixed marks.

For an arbitrary residual subspace S of K, a block can now remove `min(gamma,dim S)`. Choose blocks successively; a q-block stack has generic rank `min(gamma q,Z)`. The cross-head nonvanishing conditions from Section2 coexist. This proves (6).

External input: J.S. Milne, *Algebraic Groups*, corrected2022 edition, Corollary17.3, printed p.353: https://www.jmilne.org/math/Books/iAG2022.pdf . The projective bad locus, smoothness and connected solvability hypotheses have all been checked. The particular detector and stack assertions are proved here, not imported from Milne.

## 6. Critical counts and the parity bridge

For either nu in{1,3}, let `h=(a+nu-2)/2`, `k=(a nu+gamma)/4`, and `m=h+2q`. Then the exact identities are

\[
4Z=C-\gamma(2a+\nu-4),
\quad R_{\rm candidate}=aq+k,
\quad (aq+k)(a+2m-2)-am^2=\gamma q-Z.
\tag{14}
\]

Put `D=a+2m-2`. The candidate is exactly critical if and only if

\[
\boxed{(\gamma-4)D<C\le\gamma D.}
\tag{15}
\]

For each width parity, the actual critical gamma is the smallest positive integer in its congruence class satisfying the right inequality. It decreases in steps of4 as m grows. Once gamma is at most an available maximum, all lower positive gamma in that class are available by the same sufficient conditions. Thus direct coverage continues through all later ceiling changes. Keeping a fixed maximal k indefinitely would not justify criticality.

For a>=13,a!=15, G and tau in (2) make nu3 surplus G and nu1 surplus tau available. All smaller surpluses in their respective classes are available as well. The nu1 direct tail starts at L(a). The nu3 direct tail starts at the first opposite-parity width n with `G(a+2n-2)>=C`.

Before that latter start, take the preceding nu1 width m=n-1. Its critical surplus is tau=G+2. The width-one border theorem in `sources/WIDTH_ONE_BORDER_AND_BOTH_ODD_TAILS.md`, Sections1–2, gives

\[
\operatorname{Spans}(a,m,r)\Longrightarrow
\operatorname{Spans}(a,m+1,r+s+1)
\quad\text{if }r\ge s(m-\lfloor s/2\rfloor).
\tag{16}
\]

Here the new candidate surplus is tau+2=G+4. Its upper critical inequality holds by the old one. Its strict lower inequality is exactly `G(a+2n-2)<C`, which defines the interval before the direct nu3 start. Hence the bridge reaches precisely the expected ceiling throughout the interval; at the first width where `G(a+2n-2)>=C`, the direct nu3 construction takes over.

The border budget is also verified. At a nu1 width its difference is

\[
r-s(m-\lfloor s/2\rfloor)=q+k-s\lceil s/2\rceil.
\]

Since a>=3tau, the starting q is at least s^2 for the relevant a, so this is nonnegative. Specifically

\[
Z/\tau\ge(3a^2-14a+15)/4>s^2\quad(a\ge13).
\]

This proves all widths from L(a). The full ceiling and boundary audit is in `audit/QUADRATIC_BOTH_PARITY_TAIL.md`.

For a15, use the nu3 gamma3 start m416 and the nu1 gamma1 direct tail. For m=8+2q, Z=612, so q>=204 starts at416. Until the opposite-parity gamma1 direct start at m1261, the width-one candidate has gamma5 and satisfies (15); afterward the nu1 gamma1 direct tail applies. The border budget is positive throughout. This proves the exceptional threshold416 using the same new structural theorems.

Finally tau>=(a-6)/5 and L is less than2 above `(C/tau-(a-2))/2`. For a>=17 the inequality L<3a^2 follows from

\[
a^3-15a^2-32a+36>0.
\]

Its value at17 is70 and its derivative is positive thereafter. The finite a13,a15 comparisons were stated in Section1.

## 7. Exact verification and its limits

`root/verify_adaptive_literal.py` reconstructs the original a(a-1) radial rows and4k mixed-head rows, retaining the core-tail terms. It imports no produced Schur matrix or kernel. Eighteen finite exact controls cover all six gamma3 ideals in both regimes, unequal Ferrers rows at gamma5, and a three-dimensional cube plus an axis cell at gamma9, with and without padding. Every homogeneous and augmented rank agrees over the prime field of order1,000,003. The two fixed small gadgets are also checked over the rationals, and3,654 coefficient controls agree with (8).

The arbitrary-a and arbitrary-gamma conclusion follows from Sections3–6, not from extrapolating those finite computations. Independent reviews cover the actual scaling, common fixed marks, degree bounds, Borel argument, core dimensions and exact ceiling transition. There is no local Lean/lake verification of these geometric lemmas and no acceptance claim for the parent.

## 8. Bounded factors and generic rank

Let N=am^2. Surjectivity in (1) makes an N-by-N minor of the ORIGINAL parameter Jacobian a nonzero polynomial in the actual factor entries. Each entry has degree2, so this minor has total degree at most2N and degree in each variable at most2N. A nonzero polynomial of individual degree at most2N cannot vanish on the full product grid `{0,...,2N}` in every variable, by induction using the univariate root bound. Thus some grid choice makes that minor nonzero.

Fix that integer choice of x,y,z, each in `Fin(2N+1)`. The tangent map is onto, so for EVERY complex tensor T there exist u,v,w satisfying (1). The factors are fixed before T, exactly as required by the copied parent statement.

The same Jacobian shows dominance of the sum-of-rank-one-tensors map. Its constructible image contains a nonempty Zariski open. The rank-at-most-r-1 locus has closure dimension at most `(r-1)(a+2m-2)<am^2`. On a nonempty open, therefore, the tensor rank is exactly r=R_a(m). This is a generic-rank statement; it does not assert that all tensors have rank at most r. The universal quantifier in the parent refers to tangent expansions with the three types of varying vectors.

## 9. Literature, overlap, and remaining target

The refreshed primary review in `literature/PRIMARY_LITERATURE_REVIEW.md` covers Friedland's Conjecture5.1 and classical listed cases; Lickteig; Abo–Ottaviani–Peterson; Gesmundo; Draisma; Blomenhofer–Casarotti; Bruzda–Friedland–Zyczkowski; and the2026 concise-secant work of Jagiella–Jelisiejew, with theorem-level applicability limits. It is a targeted review, not a certificate that every publication has been checked.

The prior internal nu1 multi-triple theorem already gave many surplus ranges and a quadratic tail of ONE parity. The previous gamma3 Borel result already gave a cubic both-parity start. Those ranges remain prior work. This continuation proves arbitrary growing nu3 surplus, strengthens the nu1 companion range, and joins the two parity tails with exact ceilings. It does not establish global priority for the resulting special-family theorem.

The assigned parent stays OPEN. The remaining family includes odd first axes and widths below these sufficient starts that are not already covered by earlier special cases or anchors. There are infinitely many possible first axes; reducing each axis to finitely many pre-tail widths does not make the global remainder finite. See `NEXT_OBSTRUCTION.md` for the structural limit of the present method and the precise next research problem.
