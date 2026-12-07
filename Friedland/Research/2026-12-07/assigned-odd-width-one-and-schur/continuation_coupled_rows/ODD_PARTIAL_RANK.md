# An odd first-axis partial tangent theorem from a three-dimensional component

2026-12-07. Paper-level proof and literal finite-field matrix checks. This is an exact theorem about the restricted pure-point construction and the additional first-factor arms specified below. It does not prove injectivity of the omitted mixed long-factor arms, the full assigned square parent, or a general coupled-head transfer. No literature priority or Lean verification claim is made.

## 1. Statement and definitions

Work over an algebraically closed field of characteristic zero. Let

\[
t\ge1,\qquad 1\le h\le t,\qquad q\ge1,\qquad
a=2t+3,\quad W=2q,\quad m=h+2q,\quad e=t-h.
\]

Split the first vector space as

\[
A=A_0\oplus A_1\oplus\cdots\oplus A_t,
\quad \dim A_0=3,\quad\dim A_i=2\ (i>0).
\]

Split each long space into an `h`-dimensional core and `q` head blocks of dimension two. In every head block put three pure points with first factor in `A_0`, and two pure points with first factor in each `A_i`, `i>0`. Each pure long factor has head supported in that block, together with an arbitrary core tail. Thus there are

\[
r_0=(2t+3)q=aq
\]

pure points. They contribute all three tangent arms. Let `k>=0` be an integer. Add `k` generic marked rank-one products in the common `h`-by-`h` core; these contribute only the first-factor arms `A tensor y_l tensor z_l`. Write `r=r_0+k`.

**Theorem.** On this irreducible restricted parameter space the generic partial conormal dimension is exactly

\[
\boxed{\quad
\delta_{\mathrm{partial}}
=a\,[h^2-(2e+1)q-k]_+.
\quad}                                                    \tag{1}
\]

The mixed first factors may be chosen arbitrarily nonzero when these first arms are restored to genuine full tangents. Consequently zero in (1) is a sufficient condition for full actual tangent span at `r` genuine points.

The proof below uses actual factors and explicit rational row elimination. It does not substitute independent arbitrary residual planes for correlated factor data.

## 2. Why the unperturbed small seed loses dimensions

For any collection of `v` rank-one points contained in a product subspace of dimensions `(a',b',c')`, their full tangent sum in the ambient `(a,b,c)` format has dimension at most

\[
a'b'c'+v[(a-a')+(b-b')+(c-c')].
\]

Thus it loses at least

\[
[v(a'+b'+c'-2)-a'b'c']_+
\]

dimensions against the sum of individual tangent dimensions. This follows simply by splitting the tangent arms into the internal product subspace and its three external directions. It is an upper bound on this specialized configuration, not a generic defect theorem.

In particular, three points literally contained in `3 tensor 2 tensor 2` lose at least three dimensions. Using `q` disjoint such head blocks incurs at least `3q` dimensions of loss. The arbitrary core tails in Section 1 are therefore essential. Setting all three-point tails to zero is not a valid perfect-count construction.

The prior optional-singleton construction has the analogous known loss `u(u-1)` for `u` pure points on one first-factor line. See the pinned source listed in Section 9. The present theorem uses a three-dimensional first summand and an explicit non-affine tail relation instead of such a singleton.

## 3. Exact equations within one three-point head block

For a witness choose the three first factors as a basis `x_1,x_2,x_3` of `A_0`. Use this basis for the three scalar conormal components. In the two head coordinates choose

\[
y_1=e_0,\quad y_2=e_1,\quad y_3=e_0+e_1+u,
\qquad
z_1=f_0,\quad z_2=f_1,\quad z_3=f_0+f_1+v,
\]

where `u,v` are core vectors. The first two tails have been set to zero for this witness. This is allowed in the unrestricted parameter family; equivalently, an invertible triangular change of long-factor basis can remove them.

Write `F_j` for the scalar bilinear core component. After all own arms and the radial equations at the three points, the remaining local strip variables can be written as covectors `phi_j,psi_j`, and **the exact three remaining relations are**

\[
\boxed{\quad
\phi_j(v)+\psi_j(u)+F_j(u,v)=0,
\qquad j=1,2,3.
\quad}                                                     \tag{2}
\]

Here is a direct elimination, to specify all signs. For component 1, the first head row and column vanish, the remaining head entry is killed by the radial equation at point 2, and the surviving strips are `H_{1,C}=phi_1`, `H_{B,1}=psi_1`. The radial equation at point 3 is (2). For component 2 the roles of the two head indices are exchanged, giving the same relation.

For component 3 put `H_{0,C}=phi_3`, `H_{B,0}=psi_3`. The long-factor arms at its own point imply

\[
H_{1,C}=-\phi_3-F_3(u,\cdot),\qquad
H_{B,1}=-\psi_3-F_3(\cdot,v).
\]

The radial equations at points 1 and 2 set `H_{00}=H_{11}=0`. The other head entries are

\[
H_{01}=-\phi_3(v),\qquad H_{10}=-\psi_3(u),
\]

and consistency is exactly (2). Thus there are six `h`-dimensional strip covectors and three genuine compatibility equations, not six strip covectors with the three dependencies discarded.

For an external point with heads `(a,b)` and `(c,d)` and core tails `U,V`, the scalar radial equations for components 1 and 2 are respectively

\[
b\phi_1(V)+d\psi_1(U)+F_1(U,V)=0,
\]

\[
a\phi_2(V)+c\psi_2(U)+F_2(U,V)=0.
\]

Modulo (2), the component-3 equation has the useful exact form

\[
(a-b)\phi_3(V-dv)+(c-d)\psi_3(U-bu)
+F_3(U-bu,V-dv)=0.                              \tag{3}
\]

These are literal restrictions of the original three tangent-arm equations.

## 4. Cross-head blocks are eliminable

At `u=v=0`, three distinct ordered head lines can be represented as `(1,lambda_j)` with three distinct `lambda_j`. A three-point block determines, in the dual first-factor coordinates, an operator `L_b` with these three eigenvalues and eigenvectors dual to its first-factor basis. Its two long head factors can use the same three ordered lines; this is compatible with the canonical head choice in Section 3 after a head basis change.

For a cross-head tensor between blocks `b` and `c`, the six long-arm constraints from each end express its four first-factor coefficient vectors in terms of one vector `w`. The remaining consistency equation is

\[
[L_b,L_c]w=0.                                      \tag{4}
\]

Thus an invertible commutator kills the entire cross-head block. This condition is a nonempty polynomial open even when both operators are conjugate to the same fixed diagonal matrix. One explicit witness is

\[
M=\operatorname{diag}(0,1,2),\qquad
S=\begin{pmatrix}1&1&0\\0&1&1\\1&0&1\end{pmatrix},
\qquad N=SMS^{-1},\qquad \det[M,N]=-1.
\]

All finitely many pairwise commutator opens coexist on the irreducible space of first-factor bases. Choose the three-point block bases there. Their values can then stay fixed throughout the tail and interpolation witnesses below.

Now put `u_b=epsilon U_b`, `v_b=epsilon V_b` in every three-point block. The cross-head coefficient matrices are unchanged; the right sides contain strip evaluations multiplied by `epsilon`. Hence cross-head entries are uniquely eliminated, with no new compatibility equations, for all sufficiently generic `epsilon`. The radial equations of an external paired point only involve its own head block and the common core, so these eliminated cross-head entries do not enter the block-local interpolation equations (3). This is the reason the several-block construction does not require independently prescribing incompatible cross-head kernels.

## 5. Recovering three common rank-one evaluations per block

First treat `h` of the external paired components as interpolation data. For each `j=1,...,h`, put its two head points on the edges `(e_0,f_1)` and `(e_1,f_0)`. Choose independent core bases `U_j` and `V_j` and use tails

\[
(\eta U_j,\eta V_j),\qquad
(\eta U_j,2\eta V_j),
\]

respectively. In the three-point block choose

\[
u=\epsilon U_1,\qquad v=\epsilon V_1.
\]

Take `epsilon` to zero first, with `eta` fixed and nonzero. The external radial equations solve all six strip covectors uniquely. For each coordinate `j`, the solutions are

\[
\begin{array}{c|cc}
&\phi_i(V_j)&\psi_i(U_j)\\\hline
i=1&-\eta F_1(U_j,V_j)&-\eta F_1(U_j,V_j)\\
i=2&-\eta F_2(U_j,V_j)&-2\eta F_2(U_j,V_j)\\
i=3&3\eta F_3(U_j,V_j)&4\eta F_3(U_j,V_j).
\end{array}
\]

The first two scalar strip systems are diagonal interpolation systems. The third has coefficient matrix `[[1,-1],[-2,1]]` for every basis coordinate, of determinant `-1`. All strip solves are therefore genuine nonzero determinant witnesses on the same actual factor space.

Divide (2) by `epsilon eta`. At the limit its three rows are

\[
-2F_1(U_1,V_1)=0,\quad
-3F_2(U_1,V_1)=0,\quad
7F_3(U_1,V_1)=0.                                  \tag{5}
\]

They impose one **common rank-one evaluation on all three scalar components**. An arbitrary nonzero product `U tensor V` can be used: extend its factors to the interpolation bases. No arbitrary Grassmannian position assertion is involved.

There are `e=t-h` remaining external paired components in the block, supplying `2e` further points. Keep their tails unscaled. Because every solved strip is `O(eta)`, their three scalar radial equations tend, as `eta` goes to zero, to the three-component rank-one evaluations at their freely selected tail products. These `2e` products and the one product in (5) can be chosen independently. Therefore each width-two block supplies `2e+1` independent common rank-one evaluation slots in the three-dimensional component.

The blocks have independent head and tail parameters, so all `q(2e+1)` products can be chosen independently. The `k` marked core products give another `k` common evaluations. Rank-one products span the matrix core; by sequential selection and nonzero minors, generic such products have rank `min(h^2,q(2e+1)+k)`. Consequently the three-dimensional component has remaining dimension at most

\[
3[h^2-q(2e+1)-k]_+.
\]

The successive limits used here are limits of rational row-equivalent systems at nonzero parameters. A nonzero minor of the limiting matrix gives a nonzero rational minor before specialization. The finitely many required determinant conditions intersect, and lift successively to nonzero `eta` and `epsilon`. This only proves the stated partial rank, not independence of additional coupled mixed arms.

## 6. Paired components and exactness

Fix a two-dimensional first component. In each width-two head block its external pure points number

\[
2(t-1)+3=2t+1=2h+(2e+1).
\]

Its own long-factor arms kill its head-by-head conormal entries, including cross-head entries, by distinct first-factor slopes. There are `4h` strip variables. The repeated-derangement witness assigns `h` basis labels to each of the two edges, solves these `4h` variables, and leaves `2e+1` external rank-one products, each evaluated on both scalar first coordinates. Scaling the two basis tails to zero makes these leftover equations literal core evaluations. This is exactly the previous paired-strip argument, now with `2t+1` external points per block. The extra point is supplied by the three-dimensional component.

For this fixed pair, the external long-factor head coordinates and tails are free actual variables. The three points from the exceptional component need not satisfy its cross-head determinant in this pair-specific witness: that determinant is a separate nonzero polynomial and can be imposed afterward. Likewise the pair's witness need not retain the canonical exceptional-component tail choice of Section 3. The underlying unrestricted head/tail parameter space is irreducible. Thus the nonzero pair-rank minors, the exceptional-component rank minor, and all required strip determinants coexist. The partial conormal system is block diagonal by first-factor summands; this argument does not assert simultaneous freedom of residual kernels for a coupled mixed-core system.

Each of the `t` pairs therefore has remaining dimension at most

\[
2[h^2-q(2e+1)-k]_+.
\]

Adding the components proves the upper bound in (1). For the reverse bound, every pure tangent has dimension at most `a+2m-2`, and every added first arm has dimension at most `a`. Direct calculation gives

\[
am^2-r_0(a+2m-2)-ak
=a[h^2-(2e+1)q-k].
\]

Taking the nonnegative part proves exactness.

## 7. Consequences and the exact remaining map

For any expected point count

\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\qquad k=r-aq\ge0,
\]

define the parameter slack `sigma=r(a+2m-2)-am^2` and put `A=h^2-(2e+1)q-k`. Then

\[
\boxed{\quad aA=2k(m-1)-\sigma.\quad}                \tag{6}
\]

The only omitted tangent directions are the two long-factor arms of the `k` mixed points; after their radial redundancies they have at most `2k(m-1)` new dimensions. Formula (6) is an exact budget identity. It supplies no injectivity theorem for this remaining map. The problem is now an actual odd-format mixed-arm map on a rigorously computed partial conormal, rather than a singleton-based dimension guess.

Two direct infinite corollaries, without any omitted-arm theorem, are:

- For every `h>=2`, choose `t=h`, `q=h^2`, `k=0`. Then `(a,m,m)=(2h+3,2h^2+h,2h^2+h)` has full tangent at the perfect count `r=(2h+3)h^2`.
- For every `h>=2`, choose `t=h`, `q=h^2-1`, `k=1`. Then `(a,m,m)=(2h+3,2h^2+h-2,2h^2+h-2)` has full tangent at its expected count `r=(2h+3)(h^2-1)+1`, using only the marked first arms in addition to the pure tangents.

The dimension lower bound therefore gives the expected complex generic ranks in these two families. These are consequences of this construction; their coverage against all literature and previous research has not been audited, so they are not claims of new-to-literature families.

Full tangent span is also sufficient for the original bounded integer witness: a maximal original Jacobian minor is a nonzero polynomial of total degree at most `2am^2`, and cannot vanish on the entire grid `{0,...,2am^2}` in every factor variable. The latter follows by induction from the univariate root bound. This implication concerns the original Jacobian, not merely the partial or normalized matrix.

## 8. Executed verification

`literal_partial.cpp` builds the original three-arm conormal rows for every pure point and only the first arms for the additional marks. It uses no strip interpolation or corank formula in its rank computation. `verify_odd_partial.py` generates the actual factors, computes the proposed expected ranks independently from (1), and invokes this exact modular elimination.

Executed at both primes 1009 and 1013: 30 generic instances, two explicit canonical perturbed-tail instances, and two zero-tail negative controls; all 34 rank results match. No retries were used. The largest positive perfect example is `(7,10,10)`, `r=28`, with original matrix `756 by 700` and rank 700 at both primes, both for generic factors and for the explicit canonical perturbed-tail family. The zero-tail controls on the same dimensions have rank 688, displaying exactly the predicted twelve-dimensional loss from four unperturbed head blocks.

All original factor files, seeds, ranks, and SHA256 values are saved in `odd_partial_results.json`. These finite checks support the implementation and the small examples. The arbitrary-parameter conclusion relies on Sections 3–6, not on extrapolation from the checks.

## 9. Source provenance and limits

The existing optional-singleton obstruction and paired-strip proof were read in the exact pinned source:

`Friedland/Research/2026-12-07/unequal-pair-partial-rank/PROOF.md`, commit `0bc1adfc96be88a437e0ca0a64896424fe375c62`, blob `1834ce869ebab6215f6fb6ec62deff6d22f9812a`.

URL: <https://github.com/miracleyacchi-lab/open-math-research/blob/0bc1adfc96be88a437e0ca0a64896424fe375c62/Friedland/Research/2026-12-07/unequal-pair-partial-rank/PROOF.md>.

Other local sources inspected were the current disjoint-component proof and the previous shared-core theorem. The new ingredient here is the exact non-affine three-point relation (2), its common-evaluation witness (5), and the cross-head commutator elimination (4). No new external literature search was needed for these algebraic calculations.

Unproved here: extension of the dynamic pole ownership construction to this exceptional component; joint realization of independently prescribed residual systems coupled by mixed core arms; all odd square formats; arbitrary rectangles; geometric Lean formalization. The assigned parent remains open.
