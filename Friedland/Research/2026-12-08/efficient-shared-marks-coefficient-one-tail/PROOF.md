# A coefficient-one square tail from efficient actual shared-factor detectors

2026-12-08 JST. This is a mathematical continuation of the pinned original square-parent task. The new proof is accompanied by rational certificates, independent mathematical reviews, and exact finite-field controls of the original radial and mixed equations. It has not been checked by Lean and does not close the full assigned parent.

## 1. Exact target and the main conclusion

Let A,B,C be complex vector spaces of dimensions a,m,m. A rank-one point x tensor y tensor z has tangent space

\[
A\otimes y\otimes z+x\otimes B\otimes z+x\otimes y\otimes C.
\]

For r marked triples define the original linear tangent map

\[
\mathcal J_{x,y,z}((u_t,v_t,w_t)_{t=1}^r)
=\sum_{t=1}^r\bigl(u_t\otimes y_t\otimes z_t
+x_t\otimes v_t\otimes z_t+x_t\otimes y_t\otimes w_t\bigr).
\tag{1}
\]

Its conormal is the algebraic annihilator of its image, a subspace of A* tensor B* tensor C*. All duality here is complex bilinear; an annihilator is not a Hermitian orthogonal complement. Vanishing conormal is equivalent to surjectivity of (1). It is not the assertion that the derivative has zero kernel.

Put

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\qquad C_a=a(a-2)^2.
\]

**Main theorem.** For each odd a>=17 define s=(a-1)/2, h_1=s, h_3=s+1, and

\[
B_1=\max\left(3,\left\lceil\frac{7+\sqrt{24a-87}}8\right\rceil\right),
\qquad
B_3=\max\left(4,\left\lceil\frac{15+\sqrt{56a-23}}8\right\rceil\right).
\tag{2}
\]

For nu in {1,3}, let Gamma_nu be the largest positive integer congruent to -a*nu modulo four and at most h_nu-B_nu. These integers exist in the stated range. Set

\[
M_\nu=h_\nu+2\left\lceil
\frac{C_a-\Gamma_\nu(2a+\nu-4)}{4\Gamma_\nu}
\right\rceil,
\qquad M(a)=\max(M_1,M_3).
\tag{3}
\]

For every integer m>=M(a), there exist R_a(m) actual marked triples for which (1) is onto. Consequently

\[
\boxed{\operatorname{grank}_{\mathbb C}(a,m,m)=R_a(m)
\quad(m\ge M(a)).}
\tag{4}
\]

The threshold satisfies

\[
\boxed{M(a)=a^2+\sqrt{7/2}\,a^{3/2}+O(a).}
\tag{5}
\]

A simpler sufficient bound, retaining both width parities, is

\[
\boxed{m\ge a^2+4a\lceil\sqrt a\rceil+4a
\quad\text{for every odd }a\ge101.}
\tag{6}
\]

The sharper local gates in section 6 can also be used individually outside the main theorem's stated range. The threshold in (3) is a sufficient threshold for this proof, not a necessary bound for Friedland's conjecture. Earlier established ranges remain available and can be combined by taking their union.

Moreover, if N=am^2 and D_grid=2N+1, the factors in (1) can be chosen with every coordinate in {0,1,...,2N}. These factors are fixed before the arbitrary target tensor in the surjectivity assertion. This is the bounded-factor conclusion of the original assigned parent on the stated range.

## 2. Head/core parameters and exact critical arithmetic

Choose nu in {1,3}, put h=(a+nu-2)/2, and write

\[
m=h+2q,\qquad r=aq+k,\qquad\gamma=4k-a\nu>0.
\tag{7}
\]

The construction has q width-two head blocks, each with a pure full tangent points, and k common mixed points in a core of dimensions a,h,h. Each block shares the same mixed points. The full expected mixed-core conormal is

\[
Z=ah^2-k(a+2h-2).
\]

For the critical count r=R_a(m), put D=a+2m-2 and sigma=rD-am^2. Exact expansion gives

\[
\gamma D-C_a=4\sigma,\qquad 0\le\sigma<D,
\qquad 4Z=C_a-\gamma(a+2h-2),
\]

and therefore

\[
\boxed{\gamma q-Z=\sigma\ge0.}
\tag{8}
\]

The critical gamma is the smallest integer in the residue class -a*nu modulo four that is at least C_a/D. It is positive, and nonincreasing as m increases within a fixed parity. Equivalently its residue is one modulo four for odd m and three modulo four for even m. These congruences, not a real approximation to the critical rank, determine the actual integer point count.

Reserve gamma covectors in each core factor. Let A0,B0,C0 be their common kernels, of dimensions

\[
p=a-\gamma,\qquad b=h-\gamma,\qquad b.
\tag{9}
\]

All mixed factors lie in A0 times B0 times C0. This is an irreducible parameter space of actual factors. We prove nonzero detector minors and core minors in that same space.

## 3. The efficient local detector and the arbitrary-ideal argument

The exact radial equations and their reconstruction are pinned in `sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`. At monomial tail values

\[
Z_{\rm ord}:t^3,\ldots,t^{s+1},\quad Z_*:t,
\qquad Y_{\rm ord}:t^{s+1},\ldots,t^{2s-1},\quad Y_*:t^3,
\]

the homogeneous radial solution has one free star variable per slice in nu1 and two additional E variables per slice in nu3. E tails are zero. For a core tensor alpha beta chi with Y slot of power s+1+u and Z slot of power l, u>=0,l>=4,u+l<=s, the actual star inhomogeneity is

\[
c(u,l)\alpha_i t_i^{s+u+l-4},
\qquad c(u,l)=\left\lfloor\frac{l+(u\bmod2)}2\right\rfloor-1>0.
\tag{10}
\]

Both mixed core-tail terms are retained in the underlying equations. For this specific tested tensor they vanish because beta,chi annihilate the marked star and E factors.

The new overlapping gadget uses five first slices, nodes 1,2,3,4,5, and two actual star marks with first rows

\[
X=\begin{pmatrix}1&1&1&0&0\\0&0&1&1&1\end{pmatrix}.
\]

With D=diag(1,2,3,4,5), its homogeneous matrix H=[XD^3;XD^4;X;XD^2] has rank five. Its cokernel has dimension three. The exact matrices in `root/EFFICIENT_THREE_ROW_GADGET.md` prove that the response Q_n:ker X -> coker H is an isomorphism for every integer n>=1. This is an eight-term rational exponential determinant with a strict sign proof; finite tests of n are not its justification.

More is needed than this single-exponent assertion. For any three distinct pairs (first index, exponent), the three columns can be made independent with one common vector for every repeated first index. There are precisely three cases: three different indices, one repeated index, or all indices equal. The first uses the isomorphisms Q_n. The second uses two independent exponential profiles on nodes 1,2. The third uses a fixed three-node minor on 1,3,4 and a generalized Vandermonde determinant. The detailed local proof and its exact constants are in the same file.

Combining five-slice/two-mark groups, three-slice/one-mark groups, and four-slice invertible padding gives n slices and d residual rows whenever n+d is divisible by four and 5d<=3n. For 3d>n the counts are

\[
b_5=(3d-n)/4,\quad b_3=(3n-5d)/4;
\]

for 3d<=n use d three-slice groups and (n-3d)/4 padding groups. This replaces the former three-slices-per-residual-row cost.

Let I be a lower ideal of gamma cells in the three reserve coordinate chains. Project to the last two indices, let lambda_j be the resulting row lengths, and put e_j=sum_{v<j}lambda_v. Assign Y powers s+1+e_j and Z powers 4+l. Then d_cell=e_j+l takes all values from zero to the projection size minus one without repetition. The exponents n_cell=s+d_cell meet (10) when

\[
\boxed{\gamma\le s-3.}
\tag{11}
\]

Give gadget g its own positive scale R_g and the local component of alpha_i the factor R_g^(M*i), with M>=gamma. All weights M*i+d_cell are distinct. In the block expansion of a selected detector determinant, the lexicographically largest monomial in the independent scales has a unique assignment of columns to row groups. Its coefficient is a product of nonzero local determinants, each on at most three cells. Hence the whole determinant is a nonzero polynomial.

Independence of the named reserve covectors is a nonempty open condition in the same parameter space, so it can be imposed simultaneously. Transport these covectors to a fixed abstract reserve basis by an actual first-factor basis change. For each ideal this gives a nonzero actual augmented minor in the common fixed-support family. There are finitely many ideals of a fixed size. Their nonempty opens, together with a core-rank open, intersect. The pure head block may depend on the ideal; the mixed tuple used in the final stacking is shared.

For nu1 take n=a,d=gamma. Under (11), 5gamma<=3a holds automatically. This proves full gamma-row detection for every required lower ideal in nu1.

## 4. The full-surplus nu3 lift

Losing even two rows per head block would not suffice at every critical width, because sigma in (8) can be small. We therefore retain all gamma rows in the second parity.

Take one prior five-slice/four-mark nu3 gadget, with homogeneous rank fifteen and one scalar residual. Its exact rational certificate is in `sources/FIVE_SLICE_SCALAR_GADGET.md`; its response is positive for all exponents n>=4. On the other n=a-5 slices use the preceding ordinary construction with d=gamma-1 residual rows and k0=(a+gamma-6)/4 star marks.

Let X0 be this ordinary first-row matrix and K0=ker X0. Every column of X0 is nonzero, and [X0;X0D^j] has rank 2k0 for j=1,2. These facts follow block by block from two private pairs in the overlapping five-slice gadget and distinct positive nodes in the other blocks.

Choose a generic d-plane W in K0. The proof in `core/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md` establishes

\[
W\cap D W=W\cap D^2W=0.
\tag{12}
\]

Here is the incidence count. A failure gives a two-plane spanned by v,D^jv inside W. Eigenlines are excluded by the nonzero columns of X0. Such v lies in a projective space of dimension n-2k0-1, and containing its two-plane has codimension 2(n-k0-d) in Gr(d,K0). The dimension excess is 2d-n-1<0. The degree bound (11) gives d<=n/2-2, so all necessary margins are strict.

In the algebraic annihilator U=W^perp choose n/2 first rows Y. They can simultaneously satisfy

\[
\det[Y;YD]\ne0,\qquad\det[Y;YD^2]\ne0.
\tag{13}
\]

For a projective kernel vector v, the two restricted functionals v,D^jv on U have rank two except on a locus of dimension at most d; their rank is never zero by (12). The rank-two locus imposes n conditions on the n/2 rows, against a projective parameter dimension n-1. The rank-one locus imposes n/2 conditions against dimension at most d<n/2. Both bad projections are proper closed sets. Their complements intersect, proving (13).

Use these Y rows for E-only actual mixed points, with both long factors E and zero first coordinates on the special five slices. Their right sides on reserved test tensors are zero. They kill exactly the 2n ordinary E variables and do not change any of the star residuals. The total point count is

\[
4+k_0+n/2=(3a+\gamma)/4,
\]

and the homogeneous rank is 3a, leaving exactly gamma residual rows.

The reserve is the direct sum of the special reserve line and W. If a gamma-cell ideal uses at most gamma-1 first indices, their ordinary components can be chosen freely and extended to W; Laplace expansion in the special scale gives a nonzero coefficient, and the resulting open intersects (12). If it uses gamma first indices, it is necessarily the pure first-axis ideal. Put one reserve vector entirely in the special line and choose W so that its ordinary single-exponent detector is an isomorphism. This open also intersects (12). Thus the same reserve constraint is respected in every case. This proves full gamma-row detection for nu3 under exactly (11) and gamma congruent a modulo four.

## 5. Exact common core and the original full tangent map

For fixed supports (p,b,b) as in (9), the full mixed-core tangent sum splits into four disjoint tensor sectors. If T0 is its central tangent sum, then

\[
\dim T=\dim T_0+\gamma\rho_{BC}+\gamma\rho_{AC}+\gamma\rho_{AB},
\tag{14}
\]

where the pair-product ranks are generically min(k,b^2),min(k,pb),min(k,pb). This identity is proved in the pinned `sources/RESTRICTED_CORE_WITH_DEPENDENT_FIRST_FACTORS.md`; it does not assume independence of the individual mixed first vectors.

Because p=a-gamma is even, the exact pair-core theorem in that source applies. Put

\[
T=\max\left(2,\left\lceil\frac{2k}{p}\right\rceil\right).
\]

If

\[
\boxed{T\le b,\qquad b^2-k\ge T(b-1),}
\tag{15}
\]

then the central tangent dimension is k(p+2b-2), all pair-product lists are independent, and (14) gives core conormal exactly Z. The proof distributes points among two-dimensional first-factor summands and uses actual external first arms. No independently assignable abstract Schur rows are assumed.

The common fixed-support parameter space is irreducible. Intersect the core-rank open with the finitely many detector opens. For that one mixed tuple, the inherited Borel fixed-plane argument proves that every residual subspace S admits an actual head block of rank min(gamma,dim S). Specifically the universal bad gamma-plane locus is a closed subvariety of a projective Grassmannian. The connected solvable shear/triangular group fixing the marked supports would give a fixed plane in it. Shears confine a fixed gamma-plane to the fully reserved sector; its remaining torus and triangular invariance makes it a product-chain lower ideal. Sections 3--4 exclude all of them. The external fixed-point theorem is Milne, *Algebraic Groups*, Corollary 17.3; the actual confinement and detector arguments are separately proved in the pinned project sources.

Successive blocks therefore leave conormal [Z-gamma*q]_+ in this restricted family. The intrinsic cross-head commutator nonvanishing opens coexist with these block minors in the unrestricted pure-block family. The original border reconstruction in `sources/EXTENDED_CORE_BORDER_AND_SCHUR.md` consequently gives full rank for the original map (1) whenever Z<=gamma*q. At the critical point count this inequality is exactly (8).

Positive corank in the restricted family is not automatically the generic corank of the unrestricted tensor format. Our use here is the zero-corank conclusion, which is an actual full-rank witness for that unrestricted format.

## 6. The integer thresholds

The combined local sufficient gates are

\[
\gamma\equiv-a\nu\pmod4,\quad0<\gamma\le s-3,
\quad k=(a\nu+\gamma)/4,\quad\text{and (15).}
\tag{16}
\]

For nu1, gamma<a/2 makes T=2. In terms of b=s-gamma, condition (15) follows from

\[
b\ge3,\qquad8b^2-14b+17-3a\ge0.
\tag{17}
\]

For nu3, T<=4; with b=s+1-gamma, a sufficient version is

\[
b\ge4,\qquad8b^2-30b+31-7a\ge0.
\tag{18}
\]

Solving these two upward quadratic inequalities gives (2). For each parity, the allowed critical surplus is at most Gamma_nu precisely when C_a<=Gamma_nu(a+2m-2). Solving this inequality on m=h_nu+2q gives (3). Smaller positive critical surpluses satisfy all the gates as well, since b increases and k decreases. This proves the uniform two-parity conclusion rather than just a sequence of selected widths.

The complete ceiling, positivity, simple-bound, and numerical threshold arithmetic is in `arithmetic/COEFFICIENT_ONE_TAIL.md`. The asymptotics follow already from

\[
\Gamma_1=a/2-\sqrt{3a/8}+O(1),\qquad
\Gamma_3=a/2-\sqrt{7a/8}+O(1).
\]

Substitution into (3) yields the leading excesses sqrt(3/2)*a^(3/2) and sqrt(7/2)*a^(3/2), respectively. Their maximum proves (5).

## 7. Bounded factors and the exact generic rank

In standard coordinates, the original matrix (1) has N=am^2 rows and r(a+2m) columns. Its entries are degree-two monomials in the marked factor coordinates. The full-rank witness above implies that some N-by-N minor is a nonzero polynomial over the integers, of total degree at most 2N. This is a minor of the original matrix, not a numerator obtained after rational Schur elimination.

A polynomial with individual degree at most 2N in every variable cannot vanish on the full product grid {0,...,2N}^L unless it is zero. The proof is induction on L, using the univariate fact that a nonzero polynomial of degree at most 2N has at most 2N roots. Hence this particular original minor is nonzero at a grid point. The corresponding bounded integer factor vectors are fixed and make (1) onto for every complex target tensor. This proves exactly the existential-before-universal quantifier order required by `sources/ASSIGNED_PARENT_CONTEXT.lean` on the established range.

Finally, the map sending r triples to their sum of rank-one tensors has differential (1). Surjectivity at one point makes that polynomial map dominant in characteristic zero, so generic tensors have rank at most r. The rank-one cone has dimension a+2m-2; the closure of sums of r-1 such tensors has dimension at most (r-1)(a+2m-2)<am^2. Generic rank is therefore at least r. This proves (4). It does not assert rank at most r for every tensor, nor equate a tangent expansion with an r-term nonlinear tensor decomposition.

## 8. The architectural lower barrier and remaining work

`arithmetic/EQUAL_RESERVE_CORE_OBSTRUCTION.md` proves a separate uniform obstruction: for every odd a>=7 and every a<=m<=a^2, no choice of common-core width h in this equal-codimension-gamma reserved family can fill at R_a(m). The unused sectors alone contribute at least gamma^2(a+2b) core dimensions; exact one-dimensional-support calculations close the one exceptional residue case. This remains true even with idealized full detector efficiency and with h allowed to vary.

The lower barrier is a limitation of the specified construction, not a counterexample to Friedland's conjecture. Together with (5), it explains why the leading threshold coefficient one is reached within this architecture while the range at and below a^2 still needs a different mechanism. The reduced-reserve, coordinate-mark, and exact-overflow notes preserve concrete next steps with their missing joint-rank assertions explicitly identified.

The full conjecture, the complete original square parent, global literature priority, and a Lean kernel proof are not claimed. The proof's rigorous comparison is to the pinned prior project threshold with leading term (3/2)*a^2. The primary literature audit lists the checked external results and their precise scope.
