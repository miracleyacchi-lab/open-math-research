# Full residual detectors, star faces, and deformation of the mixed core

2026-12-08. All vector spaces and varieties are over \(\mathbb C\), and
annihilators use the bilinear algebraic pairing. This note proves an
arbitrary-dimensional statement for the actual width-two head family. The
frozen preceding bundle is not modified. Finite calculations accompanying
this note are controls, not the proof of its infinite range.

## 1. Statement and exact dependencies

Put

\[
a=2s+1\ge49,\qquad \rho=s-1,\qquad j=s\bmod4\in\{0,1,2,3\},
\qquad k=(3s+j)/4,\qquad \gamma=4k-a=\rho+j.
\tag{1}
\]

The two core factors \(B,C\) have dimension \(s\). In each choose a star
vector and \(\rho\) reserved coordinates. Initially take the \(k\) actual
mixed points to be

\[
(x_\mu,b_*,c_*),\qquad 1\le\mu\le k,
\]

with independent \(x_\mu\in A\), \(\dim A=a\). Let \(K_*\) be the
conormal of all their full core tangents.

**Theorem 1 (full residual detector at the star core).** Every
\(\gamma\)-plane \(V\subset K_*\) admits an actual pure head block whose
homogeneous strip map is injective and whose intrinsic residual map is
injective on \(V\). Its residual codomain has dimension exactly \(\gamma\).
Thus every subspace \(S\subset K_*\) admits a block of rank
\(\min(\gamma,\dim S)\) on \(S\).

**Theorem 2 (unrestricted mixed deformation).** On a nonempty open subset of
the unrestricted space of \(k\) actual mixed core tuples, the same universal
\(\gamma\)-plane detector statement holds. This open meets the open of
expected core rank. On their intersection the core conormal has dimension

\[
Z=as^2-k(a+2s-2).
\tag{2}
\]

Consequently \(q\) actual head blocks sharing one such mixed tuple can leave
residual core kernel of dimension \([Z-\gamma q]_+\). The usual original
cross-head reconstruction opens may be imposed simultaneously.

The exact pinned dependencies, all recorded in
`continuation/SOURCE_MANIFEST.json`, are:

| Content | Frozen source | Git blob |
|---|---|---|
| Actual radial and mixed equations; reconstruction | `boundary/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md` | `4de8cff192e6416b8e4f0ffe8ad3154809bb13c4` |
| Actual overflow functional and star correction | `boundary/sources/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md` | `02fe959a108b774e65d0322438464e2f3eaacc64` |
| Ordinary one- and three-row groups and scaling | `boundary/sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md` | `52fb2523512efc953fce06af485ef3be0426ccae` |
| Closed bad locus and Borel stacking method | `boundary/sources/PREVIOUS_BOREL_AND_FERRERS_PROOF.md` | `342b903d35ead3ad12509c939e5bb651a46caf92` |
| Literal-equation checking engine | `joint/boundary_literal/PREVIOUS_LITERAL_EQUATIONS.py` | `924759da2370f5cb7aa7b0f077fff1b12762ffb9` |

The first dependency establishes the meaning of the actual head family.
We do not prescribe independent abstract Schur coefficients. The new
high-degree identity is proved in `HIGHER_OVERFLOW_FORMULA.md`. The
projection-labeling and zero-coefficient-gap arguments below are also
independently developed in the accompanying root proof notes.

## 2. The original equations and the two types of response

At distinct nonzero nodes \(t_i\) with distinct squares, use pure first
factors forming a basis and long pure factors

\[
y_i=(1,t_i,Y_i),\qquad z_i=(1,t_i^2,Z_i).
\]

For the core slice \(F_i\), the strip variables \(p_i\in C^*\),
\(q_i\in B^*\), and \(c_i\in\mathbb C\) satisfy, for \(l\ne i\),

\[
(t_l-t_i)p_i(Z_l-Z_i)+(t_l^2-t_i^2)q_i(Y_l-Y_i)
+(t_l-t_i)(t_l^2-t_i^2)c_i
=-F_i(Y_l-Y_i,Z_l-Z_i).
\tag{3}
\]

Writing the mixed first factors as the rows of \(X\), the four actual
mixed head equations are

\[
\begin{aligned}
&\sum_iX_{\mu i}p_i(c_*)=0,\\
&\sum_iX_{\mu i}\bigl(t_ip_i(c_*)+F_i(Y_i,c_*)\bigr)=0,\\
&\sum_iX_{\mu i}q_i(b_*)=0,\\
&\sum_iX_{\mu i}\bigl(t_i^2q_i(b_*)+F_i(b_*,Z_i)\bigr)=0.
\end{aligned}
\tag{4}
\]

Both correction terms in (4) are retained. Take the inherited full tail
lists, with arbitrary permutations of their reserved slots,

\[
Y=(t^{s+1},\ldots,t^{2s-1};t^3),\qquad
Z=(t^3,\ldots,t^{s+1};t).
\tag{5}
\]

The pinned radial elimination has one free strip coordinate per slice.
After \(p_i(*)=t_i^3v_i\), its homogeneous mixed matrix is

\[
H_X=\begin{bmatrix}XD^3\\XD^4\\X\\XD^2\end{bmatrix},
\qquad D=\operatorname{diag}(t_1,\ldots,t_a).
\tag{6}
\]

A reserved-reserved tensor with first covector \(\alpha\) has extra column

\[
Q_f(\alpha)=
\begin{bmatrix}0\\0\\X\operatorname{diag}(f)\alpha\\
XD^2\operatorname{diag}(f)\alpha\end{bmatrix}.
\tag{7}
\]

Here \(f_i=t_i^{-3}\ell_{t_i}(D_{t_i}X^pD_{t_i}X^L)\) for its assigned
tail powers \(p=s+1+b,L\). The vanishing of both correction terms in (7)
follows from the two reserved long covectors annihilating the marks.

For a B-star tensor \(\alpha\otimes b_*^*\otimes\chi_L\), with
\(3\le L\le s-1\) and \(X\alpha=0\), the actual extra column is instead

\[
R_L(\alpha)=
\begin{bmatrix}0\\0\\-XD^{L-2}\alpha\\0\end{bmatrix}.
\tag{8}
\]

Indeed \(\ell_t(D_tX^3D_tX^L)=-t^{L+1}\). The fourth row's radial
inhomogeneity is \(-\alpha_it_i^L\), and its core-tail correction is
\(+\alpha_it_i^L\); they cancel exactly. We shall use \(L=4\), so (8)
becomes \((0,0,-XD^2\alpha,0)^T\). This is the essential extra column in
the full star face.

## 3. Which invariant planes must actually be detected

Let \(M=\langle x_1,\ldots,x_k\rangle\), so \(\dim M=k\), and write
\(\delta=a-k\). Take in \(A\) the connected solvable group fixing \(M\)
pointwise, generated by shears from a complement into \(M\) and a
triangular group on that complement. In each of \(B,C\), take the analogous
group fixing its star pointwise, triangular on the \(\rho\)-dimensional
complement. These groups act on the full actual-factor family, which is
larger than the monomial specializations (5).

We have \(\delta\ge\gamma\). Explicitly, if \(s=4u+j\), then

\[
a-k-\gamma=u-j+2>0\quad(u\ge6).
\tag{9}
\]

If an invariant \(\gamma\)-plane contains a tensor \(F\) having a nonzero
contraction on some \(x\in M\), the first-factor shears produce all
\(\lambda\otimes F(x,-,-)\), \(\lambda\in\operatorname{Ann}(M)\).
These are \(\delta\) independent tensors annihilating \(M\), and \(F\)
is independent of them. This contradicts \(\delta+1>\gamma\). Hence
every invariant \(\gamma\)-plane lies in

\[
\operatorname{Ann}(M)\otimes B^*\otimes C^*.
\]

In this space the full core conormal condition is exactly the absence of
the \(b_*^*\otimes c_*^*\) component. The other core tangent conditions
are already killed by \(\operatorname{Ann}(M)\). The torus has distinct
weights on the product coordinate tensors. A fixed plane is therefore a
coordinate plane, and triangular/shear invariance makes its coordinates a
lower ideal. In both long chains the reserved indices are
\(0,\ldots,\rho-1\), followed by the star index \(\rho\).

There are precisely two types to consider.

1. **Reserved-only ideals.** All \(\gamma\) cells have both long indices
   less than \(\rho\).
2. **A single full star stripe.** If a B-star cell is present, lower closure
   forces all \(s=\rho+1\) cells \((0,b,0)\), \(0\le b\le\rho\).
   Its first and C indices must be zero, since otherwise its downward box
   has at least \(2s>\gamma\) cells. No other B-star cell is possible.
   A C-star cell cannot coexist with it, since the two axes have
   \(2s-1>\gamma\) cells. There are exactly \(j-1\le2\) additional
   reserved-only cells. The C-star case is the factor-swapped version.

Thus the extra star directions are not excluded by an unjustified reserve
argument: they are explicitly classified and detected below.

## 4. Consecutive projection responses

For the remainder of the new incidence construction, take the nodes to be
all roots of \(Q_a(T)=T^a+T-1\). Formula (5) of
`HIGHER_OVERFLOW_FORMULA.md` gives the exact actual responses through every
degree used here.

### 4.1 Reserved-only Ferrers projections

Let \(J\) be the projection of a reserved-only ideal onto its two long
indices, and write \(n=|J|\). The only new cases are \(n\ge s-2\);
then the number of extra first-index cells is

\[
E=\gamma-n\le j+1\le4.
\tag{10}
\]

Orient the two long factors so the first row length \(w=\lambda_0\)
satisfies \(w\ge n-\rho+1\). For \(n\le\rho\) this is automatic. For
\(n=\rho+t\), \(1\le t\le3\), one of the row length or row count must
be at least \(t+1\); otherwise \(n\le t^2\), impossible here. Transposing
the ideal and swapping the actual long factors is permitted.

Assign C offsets \(z_l=\rho-1-l\), meaning tail powers \(L_l=3+z_l\),
and B offsets

\[
b_0=0,\qquad b_i=\sum_{v=1}^{i}\lambda_v\quad(i\ge1),
\]

meaning powers \(p_i=s+1+b_i\). These are distinct valid B slots because
\(\max b_i=n-w\le\rho-1\). On the cells of successive rows the sums
\(b_i+z_l\) form disjoint consecutive intervals, whose union is

\[
[\rho-w,\rho-w+n-1].
\tag{11}
\]

If \(w=\rho\), shift all B offsets by one. The maximum shifted offset
is at most four, so it is still in the tail list. The only selected power
\(L=3\) is then in the first row, where \(b_0=1\); its formal coefficient
is positive. In every other case all selected \(L\ge4\). All selected
actual responses therefore have nonzero monomial coefficients except for
the allowed special degree \(a-1\) column, which retains its constant term.

The product degrees \(N=p+L-2\) form a consecutive interval
\([A,A+n-1]\). It contains \(a-1\), and its reduction after multiplying
responses by the common invertible factor \(T^3\) consists of:

- distinct high monomials \(T^N\), \(A\le N\le a-2\);
- one polynomial \(dT^{a-1}-1\), possibly with \(d=0\);
- consecutive nonzero multiples of \(T^r(1-T)\), starting at \(r=0\),
  for the degrees \(N\ge a\).

The high degrees and low degrees are disjoint. These polynomials are
independent: the special polynomial has a unique highest coefficient if
\(d\ne0\); if \(d=0\), its constant polynomial is independent of the
low polynomials divisible by \(1-T\). The monomials are then independent.
Evaluation of polynomials of degree less than \(a\) at the \(a\) distinct
nodes is injective. Denote the resulting response space by \(W_0\), so
\(\dim W_0=n\).

There is a consecutive gap of zero coefficients, within degrees
\(1,\ldots,a-1\), of length

\[
g=a-n-1.
\tag{12}
\]

Indeed the largest possible low degree is \(A+n-a\), and the smallest high
degree is \(A\). This also covers an interval ending at \(a-1\), when
there are no high overflow columns and the low part is just the constant.

### 4.2 Adding first-index levels without imposing incompatible monomials

For the roots of \(Q_a\), a nonzero polynomial \(F\) of degree less than
\(a\), with a consecutive zero-coefficient gap of length \(g\) inside
degrees \(1,\ldots,a-1\), has at least \(g+1\) nonzero node values.
To prove this, use Lagrange interpolation:

\[
F(T)=\sum_i\frac{F(t_i)}{Q_a'(t_i)}\frac{Q_a(T)}{T-t_i}.
\]

For \(d\ge1\), the coefficient of \(T^d\) equals
\(\sum_i [F(t_i)/Q_a'(t_i)]t_i^{a-1-d}\). A gap of length \(g\)
therefore gives \(g\) consecutive Vandermonde equations. They have no
nonzero solution supported on at most \(g\) of the nonzero distinct nodes.

It follows from (12) that every nonzero vector of \(W_0\) has node support
at least \(a-n\). The common multiplication by \(T^3\) does not change
node support. For each nonzero first level \(i\), let \(W_i\subset W_0\)
be the span of the responses of the cells at that level. Lower closure
ensures this containment. The total of their dimensions is \(E\).

Deleting at most \(E\) rows does not lower the rank of any \(W_i\) or of
\(W_0\), because

\[
a-n>E \quad\Longleftrightarrow\quad a>\gamma.
\]

Successively choose disjoint node sets \(S_i\), with
\(|S_i|=\dim W_i\), such that restriction \(W_i\to\mathbb C^{S_i}\)
is invertible. Take \(\alpha_0=\mathbf1\), and take \(\alpha_i\) to
be the indicator of \(S_i\). Then

\[
W_0+\sum_{i>0}\operatorname{diag}(\alpha_i)W_i
\tag{13}
\]

is a direct sum: restricting a relation to the complement of all \(S_i\)
first kills its \(W_0\) term; the disjoint sets then kill each remaining
term. Consequently full \(\gamma\)-column response independence is a
nonempty open condition on the freely chosen \(\alpha_i\).

Let \(\ell\le E+1\le5\) be the number of first levels. The conditions

\[
U=\langle\alpha_0,\ldots,\alpha_{\ell-1}\rangle,
\quad\dim U=\ell,\quad U\cap DU=U\cap D^2U=0
\tag{14}
\]

are another nonempty open: \(\alpha_i=T^{3i}\) witnesses them, since all
needed exponents are less than \(a\) and distinct. The two opens intersect
in the irreducible affine space of the \(\alpha_i\). Fix a choice in their
intersection, and denote (13) by \(F\), of dimension \(\gamma\).

### 4.3 Projections below the cutoff

When \(n\le s-3\), the ordinary detector proof in the pinned efficient-star
source applies directly with all \(\gamma\) residual rows. Its actual
degree requirement is \(s\ge n+3\), depending on the projection size.
Its ordinary-group range is \(5\gamma\le3a\), which holds by (9).
The independent first covectors can be completed in \(\ker X\), since
\(a-k\ge\gamma\). The proof only uses the long slots occurring in the
projection; their offsets fit inside the actual \(\rho\) reserved tail
slots. Thus it does not require a nonexistent \(\gamma\)-dimensional
long reserve when \(\gamma>\rho\).

## 5. Incidence for a whole reserved-only plane

For \(F,U\) from (13)--(14), choose the \(k\) rows of \(X\) generically
in \(U^\perp\). The actual augmented system is

\[
XD^3v=XD^4v=X(v+P)=XD^2(v+P)=0,
\qquad (v,P)\in\mathbb C^a\oplus F.
\tag{15}
\]

For a nonzero projective unknown \([v,P]\), let \(r\) be the rank modulo
\(U\) of \(D^3v,D^4v,w,D^2w\), where \(w=v+P\). Such a point imposes
exactly \(kr\) linear conditions on the ordered rows of \(X\). The
projective rank strata have the following dimension bounds.

| Rank | Projective dimension bound | Reason |
|---|---:|---|
| 4 | \(a+\gamma-1\) | Entire unknown projective space |
| 2 or 3 | \(\gamma+\ell+6\) | One relation in \(\mathbb P^3\), one vector in \(U\), and a diagonal polynomial of degree four with kernel dimension at most four |
| 1 | \(2\ell+3\) | Each pair \((D^3v,D^4v)\), \((w,D^2w)\) has affine solution family of dimension at most \(\ell+2\) |
| 0 | Empty | (14) first forces \(v=0\), then \(P=0\) |

For clarity, the rank-at-most-three relation is

\[
(AD^3+BD^4+C+ED^2)v=u-(C+ED^2)P,
\quad [A:B:C:E]\in\mathbb P^3,\quad u\in U.
\]

The polynomial \(AT^3+BT^4+C+ET^2\) is nonzero and has at most four node
zeros. Its affine incidence dimension is at most
\(3+\gamma+\ell+4\); projectivizing the nonzero unknown subtracts one.
For rank one, a relation between \(D^3v,D^4v\) has coefficient polynomial
\(T^3(A+BT)\), with at most one node zero. The other pair has coefficient
\(C+ET^2\), with at most one node zero since squares are distinct. Ignoring
the additional constraint \(w-v\in F\) only enlarges the dimension bound.
At rank zero, \(D^3v,D^4v\in U\) force \(v=0\) by \(U\cap DU=0\).
Then \(P,D^2P\in U\) force \(P=0\) by \(U\cap D^2U=0\).

Writing \(s=4u+j\), \(u\ge6\), gives

\[
4k=a+\gamma,\qquad 2k-\gamma=2u+1\ge13,\qquad k\ge18.
\]

Since \(\ell\le5\), every stratum dimension is strictly smaller than
\(kr\). The projective incidence therefore cannot dominate the space of
\(X\), and generic \(X\) makes (15) injective. This proves homogeneous
rank \(a\) and residual rank \(\gamma\) on the entire coordinate plane,
using one actual \(X\). The resulting square augmented matrix also forces
\(\operatorname{rank}X=k\), because its rank is at most four times
\(\operatorname{rank}X\).

## 6. The star stripe and its at most two extra cells

Consider the B-star type from Section 3. Assign its base C coordinate power
\(4\), and give the reserved B coordinates powers in descending order

\[
p_b=a-2-b,\qquad 0\le b\le\rho-1.
\]

The full reserved part of the base stripe has consecutive product degrees
\(s+3,\ldots,a\). The B-star column is exactly (8) with \(L=4\).
If the projection has additional C columns of heights \(\lambda_c\),
their total height \(e\) is at most two. Give the successive extra C
columns powers

\[
L_c=4+\sum_{v=1}^{c}\lambda_v.
\tag{16}
\]

These powers are at most six and fit the actual list. Their product-degree
intervals append consecutively to the base interval: the whole ordinary
projection has degrees \(s+3,\ldots,a+e\). Its response space \(W_0\)
has dimension \(n=\rho+e\), with exactly the zero-coefficient gap of
Section 4. The number of extra first-level cells is
\(E=\gamma-1-n=j-1-e\le2\).

Apply Section 4.2 to the \(\gamma-1\) ordinary columns. They can be made
independent, with response space \(F\) of dimension \(\gamma-1\). There
are \(\ell\le3\) first covectors, including \(\alpha_0=\mathbf1\).
In addition impose the open conditions

\[
U\cap DU=0,\qquad
U\oplus D^2U\oplus\langle D^4\mathbf1\rangle
\text{ is a direct sum}.
\tag{17}
\]

They are nonempty: \(\alpha_i=T^{3i}\), \(0\le i<\ell\le3\), has
the required distinct exponents. Therefore (17) intersects the ordinary
response-independence open.

Let \(\lambda\) be the coefficient of the single B-star tensor. The
actual system, including its cancellation in the fourth row, is

\[
XD^3v=XD^4v=X(v+P-\lambda D^2\mathbf1)=XD^2(v+P)=0.
\tag{18}
\]

Here \(P\in F\), \(\dim F=\gamma-1\), and the rows of \(X\) lie in
\(U^\perp\). Put \(w=v+P\). The four vectors modulo \(U\) are

\[
D^3v,\quad D^4v,\quad w-\lambda D^2\mathbf1,\quad D^2w.
\]

Rank four still has dimension at most \(a+\gamma-1\). For rank two or
three, a relation gives

\[
(AD^3+BD^4+C+ED^2)v
=u-(C+ED^2)P+C\lambda D^2\mathbf1.
\]

The same count bounds the projective stratum by
\(\gamma+\ell+6\), since \(\dim F+1=\gamma\).

For rank one the first pair gives the same \(\ell+2\) affine bound for
\(v\). A relation between the last two vectors gives

\[
(C+ED^2)w=C\lambda D^2\mathbf1+u.
\]

The parameters are one projective relation, one scalar \(\lambda\),
\(\ell\) coordinates of \(u\), and at most a one-dimensional kernel.
Thus the \((w,\lambda)\) family has affine dimension at most \(\ell+3\).
The projective rank-one bound is \(2\ell+4\le10\).

At rank zero, (17) forces \(v=0\). Then
\(P-\lambda D^2\mathbf1\in U\), \(D^2P\in U\). Multiplying the first
inclusion by \(D^2\) and using the direct sum in (17) gives \(P=0\) and
\(\lambda=0\). There is no nonzero projective rank-zero unknown.

All these bounds are strictly below \(kr\) under (1), so (18) is
injective for generic \(X\). This proves the full stripe detector,
including both possible types of ordinary extras. Swapping the entire
actual B and C factors proves the C-star case; no omission of a core-tail
correction is involved in this symmetry.

## 7. One fixed mixed tuple and the Borel conclusion

Every constructed \(X\) has rank \(k\); the independent first covectors
used by its ideal lie in \(\operatorname{Ann}(\operatorname{rowspan}X)\).
Extend those covectors to a basis of this \(\delta\)-dimensional
annihilator. A change of basis in \(A\) sends the ordered mixed first
vectors to any fixed ordered independent tuple and the selected covectors
to the designated first coordinate covectors of its annihilator. This
transports the actual pure factors as well. Both long mixed factors are
already the fixed stars. Thus every coordinate ideal has a witness for
exactly the same fixed mixed tuple; unrelated planes or residual row spaces
are not identified.

In \(\operatorname{Gr}(\gamma,K_*)\), the locus of planes on which every
admissible actual head has rank less than \(\gamma\) is closed. It is the
intersection of the vanishing loci of the corresponding augmented minors,
and is projective. It is preserved by the connected solvable product group
of Section 3. If nonempty, the Borel fixed-point theorem would produce an
invariant plane. Sections 3--6 exclude every such plane. Hence the bad
locus is empty, proving Theorem 1.

The fixed-point theorem used here is the same one as in the frozen proof:
Milne, *Algebraic Groups*, corrected 2022 text, Corollary 17.3,
<https://www.jmilne.org/math/Books/iAG2022.pdf>.

For any subspace \(S\) of dimension at least \(\gamma\), restrict to a
\(\gamma\)-plane in it; for a smaller subspace, extend it to such a plane.
The core dimensions here are much larger than \(\gamma\), so this
extension is available. This proves the last assertion of Theorem 1.

## 8. Why the star-core deficit can be removed

It is not necessary to keep the final mixed tuple on the star locus. Let
\(\mathcal M\) be the irreducible parameter space of unrestricted actual
mixed tuples, and let \(E=A^*\otimes B^*\otimes C^*\) be fixed. The full
core conormal is \(K_\mu=\ker C_\mu\), where the actual core-tangent
constraint matrix \(C_\mu\) depends polynomially on the mixed factors.
The relative incidence

\[
\mathcal G=\{(\mu,V)\in\mathcal M\times\operatorname{Gr}(\gamma,E):
V\subset K_\mu\}
\tag{19}
\]

is closed, and its projection to \(\mathcal M\) is proper. This remains
true even where \(\dim K_\mu\) jumps.

Fix any pure head block \(p\) from Theorem 1. Its radial equations have a
fixed nonzero elimination minor depending only on its pure factors. On
this fixed chart the homogeneous mixed matrix and the inhomogeneous map
on core forms are polynomial in \(\mu\), up to fixed nonzero constants.
The conditions

\[
\operatorname{rank}H_{p,\mu}=a,\qquad
\operatorname{rank}[H_{p,\mu},Q_{p,\mu}|_V]=a+\gamma
\tag{20}
\]

therefore define an open subset of \(\mathcal G\). They can equivalently
be expressed directly by original augmented minors.

At the special star tuple \(\mu_*\), these opens, as \(p\) varies, cover
the projective fiber \(\operatorname{Gr}(\gamma,K_*)\). A finite subcover
\(p_1,\ldots,p_L\) exists. The complement of their union is closed in
\(\mathcal G\), so its proper projection is closed in \(\mathcal M\)
and does not contain \(\mu_*\). On the complementary nonempty open,
every \(\gamma\)-plane in every \(K_\mu\) has a detector. This proves the
openness assertion of Theorem 2 without assuming constant core rank.

The expected core-rank open is nonempty. Indeed \(k\le a\) and
\(k-1\le(s-1)^2\). Normalize independent mixed first factors to
\(e_1,\ldots,e_k\). For a slice indexed by \(i\le k\), its own B/C
tangent has dimension \(2s-1\). Modulo it, the other \(k-1\) rank-one
products are generically independent in a space of dimension
\((s-1)^2\). For each fixed \(i\), this follows by freely choosing those
other products to map to independent basis products of the quotient; the
finitely many resulting nonempty rank opens intersect. In an inactive
slice, the \(k\) products are generically independent in \(B\otimes C\).
Thus the total core tangent dimension is

\[
k(2s-1+k-1)+(a-k)k=k(a+2s-2),
\]

as claimed in (2). This open intersects the universal-detector open in the
irreducible space \(\mathcal M\).

There is no small-core exception here: since \(k\le s\),

\[
Z\ge as^2-s(a+2s-2)=s(2s-1)(s-1)>\gamma.
\]

Consequently the extension argument for subspaces of dimension below
\(\gamma\) also applies on the expected-rank open.

For comparison only, at the original star tuple the tangent rank is
\(a+2\rho k\), and the conormal dimension is
\(K_*=as^2-a-2\rho k\). Its excess over (2) is \(a(k-1)\). The properness
argument explains why this excess need not be paid by the final stacked
construction: the universal detector property persists after the mixed
tuple leaves the star locus.

## 9. Stacking, original-parent scope, and limits

Choose a tuple in both opens of Section 8. Successively apply its universal
detector property to the current residual core kernel. Each head removes
\(\min(\gamma,\dim S)\) dimensions. Conversely a head has only
\(\gamma\) residual rows, so the generic residual kernel dimension is
exactly \([Z-\gamma q]_+\). Finitely many choices exhibit a nonzero
original stack minor. Its open intersects the unchanged original
cross-head reconstruction opens on the same irreducible actual-factor
parameter space.

If \(m=s+2q\) and \(r=aq+k\), the exact arithmetic identity is

\[
\gamma q-Z=r(a+2m-2)-am^2.
\tag{21}
\]

Thus whenever this \(r\) is the critical count
\(\lceil am^2/(a+2m-2)\rceil\), Theorem 2 supplies full span for that
original parent format, using the pinned reconstruction theorem. Formula
(21) has the expected core \(Z\), not the larger star core \(K_*\).

The theorem in this note is stated only for (1). It is not by itself a
statement for every critical remainder \(k\), every parity of \(m\), or
every small odd \(a<49\). Ordinary lower-surplus detector results and the
one-overflow extension must be applied with their own hypotheses when the
critical remainder changes. No formal proof assistant verification is
claimed. The original Friedland problem is concluded only in the ranges
where all these hypotheses and the original-parent reconstruction and
arithmetic have separately been checked.
