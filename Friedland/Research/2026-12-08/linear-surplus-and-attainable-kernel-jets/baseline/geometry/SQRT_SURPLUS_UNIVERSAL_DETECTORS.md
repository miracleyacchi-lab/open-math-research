# Universal actual-head detectors with a square-root surplus gain

2026-12-08 JST. This note continues the frozen `next_round/` arguments without
editing them. Every vector space is over \(\mathbb C\); all annihilators use
the algebraic bilinear pairing. The result is an infinite-dimensional-family
proof, not an extrapolation from matrix samples. No priority or formal Lean
verification claim is made.

## 1. Definitions, inputs, and the new theorem

Put

\[
a=2s+1\ge49,\qquad \rho=s-1=(a-3)/2,\qquad h=s.
\]

The \(h\)-dimensional long core factors have a star vector and \(\rho\)
reserved coordinates. A mixed star tuple consists of actual rank-one points
\((x_\mu,b_*,c_*)\), with the \(x_\mu\) independent. For a positive integer
\(\gamma\) satisfying \(a+\gamma\equiv0\pmod4\), define

\[
k=(a+\gamma)/4,\qquad \delta=a-k.
\]

The **full actual-head detector property** means that every
\(\gamma\)-plane in the entire conormal of the full mixed core tangents has
some actual pure width-two head with injective homogeneous strip matrix and
injective intrinsic residual map on that plane. The residual quotient has
dimension \(\gamma\). The head is allowed to depend on the plane.

Define

\[
T_\rho=\max\{t\in\mathbb Z_{\ge0}:t(t-1)<\rho,\quad3t+13<\rho\}.
\tag{1}
\]

The set is nonempty for \(\rho\ge23\). Equivalently,

\[
T_\rho=
\min\left(
\left\lfloor\frac{1+\sqrt{4\rho-3}}2\right\rfloor,
\left\lfloor\frac{\rho-14}3\right\rfloor
\right).
\tag{2}
\]

**Theorem.** For every positive integer

\[
\boxed{\gamma\le\rho+T_\rho,\qquad a+\gamma\equiv0\pmod4,}
\tag{3}
\]

the full actual-head detector property holds at the star tuple. It also holds
on a nonempty open subset of unrestricted actual mixed core tuples, and this
open intersects the expected-core-rank open.

All lower admissible surplus levels are included in (3). In particular, this
is not only a theorem at the top value of \(\gamma\). The largest admissible
surplus is

\[
G(a)=\rho+T_\rho-igl((a+\rho+T_\rho)\bmod4\bigr).
\tag{4}
\]

Its gain over \(\rho\) is \(\sqrt\rho+O(1)\) as \(\rho\to\infty\).
Equation (4) is positive throughout the stated range.

The exact frozen inputs are:

| Input | Frozen source |
|---|---|
| Actual radial/mixed equations and reconstruction | `next_round/geometry/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`, original Git blob `4de8cff192e6416b8e4f0ffe8ad3154809bb13c4` |
| All inherited overflow responses | `next_round/geometry/HIGHER_OVERFLOW_FORMULA.md`, SHA-256 `9998dc413006487d662975a2415601de8f89fab796890e90b27b28eacb03c5c6` |
| Borel reduction, response-gap and incidence proofs | `next_round/geometry/FULL_GAMMA_STAR_CORE.md`, SHA-256 `aaeea0cad1c4871ec6e02a237e071fd2f7d9b9036affba6f099c6036a4ede286` |
| Ordinary groups and hierarchical scaling | `next_round/geometry/sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`, original Git blob `52fb2523512efc953fce06af485ef3be0426ccae` |
| Transfer to unrestricted mixed cores | `next_round/root/OPENNESS_TRANSFER.md`, SHA-256 `3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24` |

The new ingredient is a uniform Ferrers orientation bound, replacing the old
fixed gain \(t\le3\). The star-stripe construction is checked below for an
independently larger range. No new scalar interpolation identity is assumed.

## 2. Numerical prerequisites and the invariant planes

Write \(T=T_\rho\). From \(T(T-1)<\rho\),

\[
\rho+9-5T > T(T-1)+9-5T=(T-3)^2\ge0.
\]

Consequently every \(\gamma\) in (3) satisfies

\[
5\gamma\le5(\rho+T)<6\rho+9=3a,
\qquad \delta\ge\gamma.
\tag{5}
\]

Also \(\rho>3T+13\), so

\[
T\le\rho-2,\quad \gamma<2\rho=2s-2,
\quad3T+5<a.
\tag{6}
\]

Use the same connected solvable group as in the frozen full-star proof:
it fixes the mixed first span \(M\) pointwise, shears its complement into
\(M\), is triangular on that complement, fixes each long star pointwise,
and is triangular on each long complement. The first-factor shears and
\(\delta\ge\gamma\) force any invariant \(\gamma\)-plane into
\(\operatorname{Ann}(M)\otimes B^*\otimes C^*\). In this space the core
conormal condition excludes exactly the star-star coordinate. The torus and
triangular groups make the plane a coordinate lower ideal.

For completeness, a nonzero contraction of a tensor on \(M\) would produce
\(\delta\) independent complement covectors tensored with that contraction,
in addition to the original tensor. This needs at least \(\delta+1>\gamma\)
dimensions and proves the confinement. It does not assume a first reserve
that is larger than the actual \(\delta\)-dimensional annihilator.

Because \(\gamma<2s-1\), there are only two types:

1. A reserved-only lower ideal with \(\gamma\) cells.
2. One complete B-star stripe \((0,b,0)\), \(0\le b\le\rho\), together
   with \(\gamma-s\) reserved cells, or the factor-swapped C-star version.

A star cell with another positive index forces at least \(2s\) cells.
Two opposite star axes force \(2s-1\) cells. Thus there is exactly one star
cell in the second type, even when the ordinary extras grow with \(a\).

## 3. The Ferrers lemma that yields the square-root gain

**Lemma 1.** Let \(J\) be a nonempty Ferrers diagram with \(n\le\rho+T\)
cells, at most \(\rho\) rows and columns, and \(T(T-1)<\rho\). After
possibly transposing it, its largest row length \(w\) satisfies

\[
w\ge n-\rho+1.
\tag{7}
\]

**Proof.** If \(n\le\rho\), (7) follows from \(w\ge1\). Otherwise put
\(u=n-\rho\), so \(1\le u\le T\). The function \(u(u-1)\) is
nondecreasing for positive integers, and hence

\[
u^2<\rho+u=n.
\]

If both the width and height were at most \(u\), the diagram would have
at most \(u^2\) cells. At least one is therefore at least \(u+1\).
Orient that dimension as the width. QED.

Write the resulting row lengths as
\(\lambda_0=w\ge\lambda_1\ge\cdots\ge\lambda_{r-1}>0\). Assign

\[
z_l=\rho-1-l,\qquad
b_0=0,\qquad b_i=\sum_{v=1}^{i}\lambda_v\quad(i\ge1).
\tag{8}
\]

The actual tail powers are \(L_l=3+z_l\) in C and \(p_i=s+1+b_i\) in B.
Distinct rows receive distinct B offsets, with maximum
\(n-w\le\rho-1\). All C offsets are distinct and lie in
\(\{0,\ldots,\rho-1\}\). The cell sums form disjoint consecutive intervals
whose union is

\[
\{b_i+z_l:(i,l)\in J\}=[\rho-w,\rho-w+n-1]\cap\mathbb Z.
\tag{9}
\]

If \(w=\rho\), increase every B offset by one. The largest becomes
\(n-\rho+1\le T+1\le\rho-1\), still a valid actual slot. Because
\(n<2\rho\), only the first row can have width \(\rho\). The only
selected \(L=3\) cell therefore has \(b_0=1\); its actual coefficient is
positive. All other selected cells have \(L\ge4\). If \(w<\rho\), all
selected cells already have \(L\ge4\).

Thus every B/C slot is a genuine member of the inherited full tail lists

\[
Y=(T^{s+1},\ldots,T^{2s-1};T^3),\qquad
Z=(T^3,\ldots,T^{s+1};T).
\tag{10}
\]

Unused slots can be filled by the unused powers. No duplicate or out-of-list
power is used.

## 4. Actual responses and independence for all first levels

Take the \(a\) roots of \(Q_a(T)=T^a+T-1\) as nodes \(t_i\), and put
\(D=\operatorname{diag}(t_i)\). They are distinct, nonzero and have
distinct squares, as proved in the frozen overflow note.

For a reserved cell with powers \(p=s+1+b,L\), let \(N=p+L-2\).
The actual scalar response, after the common invertible multiplication
by \(T^3\), is a nonzero multiple of \(T^N\) for \(N\le a-2\),
the polynomial \(dT^{a-1}-1\) for \(N=a-1\), or a positive multiple
of \(T^{N-a}(1-T)\) for \(N\ge a\). This is the exact formula obtained
by taking the remainder modulo \(Q_a(X)/(X-t)\), not a substitution of
formal moments above their interpolation range.

Let \(J\) be the long projection of a reserved-only ideal. First suppose
\(n=|J|\ge s-2=\rho-1\). Lemma 1 and (8) give a consecutive product-degree
interval \([A,A+n-1]\) containing \(a-1\). In the unshifted case
\(A=a-w\). In the full-width shifted case \(A=s+3\). All degrees lie in
the exact inherited range \(s+2\le N\le3s-2\).

The corresponding polynomials are independent. Their high monomials and
low overflow polynomials have disjoint degree supports. If the special
coefficient \(d\) is nonzero, its highest degree is unique. If \(d=0\),
the remaining nonzero constant is independent of the polynomials divisible
by \(1-T\), by evaluation at \(T=1\). Evaluation of degree-less-than-\(a\)
polynomials at the \(a\) nodes is injective. Thus the projection response
space \(W_0\) has dimension \(n\).

Every polynomial in this response space has a consecutive zero-coefficient
gap of length

\[
g=a-n-1
\tag{11}
\]

inside the degrees \(1,\ldots,a-1\). The largest possible low degree is
\(A+n-a\), and the smallest high degree is \(A\). This description also
covers the case with no overflow columns, when the special constant is
the only low-degree contribution.

At the roots of \(Q_a\), a nonzero polynomial of degree less than \(a\)
with such a gap has at least \(g+1\) nonzero evaluations. Indeed, Lagrange
interpolation says that its coefficient in degree \(d\ge1\) is

\[
\sum_i\frac{F(t_i)}{Q_a'(t_i)}t_i^{a-1-d}.
\]

The consecutive gap gives \(g\) consecutive Vandermonde equations. Their
columns on at most \(g\) distinct nonzero nodes are independent. Therefore
every nonzero vector of \(W_0\) has node support at least \(a-n\).
Multiplication by the common nonzero node values \(t_i^{-3}\) preserves
this support conclusion for the actual scalar responses.

Let \(E=\gamma-n\) be the number of cells above first level zero. At each
nonzero first level, the corresponding response subspace \(W_i\subset W_0\)
has dimension equal to its cell count. The sum of these dimensions is \(E\),
and

\[
E\le T+1,\qquad a-n>E.
\tag{12}
\]

Deleting any at most \(E\) node coordinates preserves the rank of every
\(W_i\) and \(W_0\). Choose successively disjoint node sets \(S_i\) of size
\(\dim W_i\) on which \(W_i\) restricts isomorphically. With
\(\alpha_0=\mathbf1\) and \(\alpha_i\) the indicator of \(S_i\),

\[
W_0\oplus\bigoplus_{i>0}\operatorname{diag}(\alpha_i)W_i
\tag{13}
\]

is a direct sum. Restricting any relation to the complement of the \(S_i\)
first kills the \(W_0\) term; restriction to the individual \(S_i\) kills
the remaining terms. Full \(\gamma\)-column independence is therefore a
nonempty open condition on the first covectors.

Let \(\ell\le E+1\le T+2\) be the number of first levels. Independently,

\[
\dim U=\ell,\qquad U\cap DU=U\cap D^2U=0,
\quad U=\langle\alpha_0,\ldots,\alpha_{\ell-1}\rangle
\tag{14}
\]

is a nonempty open condition: the choices \(\alpha_i=T^{3i}\) witness it,
since all needed exponents are distinct and at most \(3T+5<a\).
The two opens intersect in the irreducible affine first-covector parameter
space with \(\alpha_0=\mathbf1\). Let \(F\) denote the resulting
\(\gamma\)-dimensional space (13).

If instead \(n\le s-3\), use the frozen ordinary groups and hierarchical
scaling proof. Its actual coefficient requirement is \(s\ge n+3\): the
largest row offset plus the column offset depends on the projection size,
not on the total number of cells. Formula (5) gives its required range
\(5\gamma\le3a\). All selected long slots fit in the \(\rho\) actual
reserved slots. Distinct scaling weights and the independent first
covectors are available because \(\delta\ge\gamma\). Thus the ordinary
proof detects the whole \(\gamma\)-cell ideal even when \(\gamma>\rho\).

## 5. The reserved-only incidence bounds with growing gain

Choose the \(k\) rows of \(X\) generically in \(U^\perp\). The actual
homogeneous matrix is

\[
H_X=[XD^3;XD^4;X;XD^2],
\]

and the whole augmented system for the reserved-only ideal is

\[
XD^3v=XD^4v=X(v+P)=XD^2(v+P)=0,
\qquad(v,P)\in\mathbb C^a\oplus F.
\tag{15}
\]

The frozen incidence argument bounds the projective unknown strata,
according to the rank \(r\) modulo \(U\) of the four displayed column
vectors, as follows:

| \(r\) | Projective dimension bound |
|---:|---:|
| 4 | \(a+\gamma-1\) |
| 2 or 3 | \(\gamma+\ell+6\) |
| 1 | \(2\ell+3\) |
| 0 | empty |

These bounds are independent of how \(F\) was obtained. The rank-at-most-three
relation has a nonzero polynomial \(AT^3+BT^4+C+ET^2\), with at most four
node zeros, one projective relation parameter in \(\mathbb P^3\), and one
vector in \(U\). The rank-one pair polynomials have at most one node zero,
using the distinct squares. Condition (14) eliminates rank zero.

Each rank-\(r\) unknown imposes exactly \(kr\) independent conditions on
the ordered rows of \(X\). For rank four the strict inequality is automatic:
\(a+\gamma-1<4k=a+\gamma\). For ranks two and three, (1) gives

\[
\ell+6\le T+8
<\frac{\rho+3-T}{2}
\le\frac{a-\gamma}{2}=2k-\gamma.
\tag{16}
\]

For rank one, this part of the construction has \(\gamma\ge\rho-1\), so

\[
k\ge\frac{3\rho+2}{4}>2T+7\ge2\ell+3.
\tag{17}
\]

The middle inequality follows from \(\rho>3T+13\):
\(3\rho+2>9T+41>8T+28\). All stratum dimensions are strictly below
\(kr\), so generic \(X\) makes (15) injective. Its square augmented
matrix has size \(a+\gamma=4k\); this also forces \(\operatorname{rank}X=k\).

## 6. Star stripes: the old cumulative-height placement works uniformly

Suppose a B-star stripe is present. Put \(t=\gamma-\rho\); here
\(1\le t\le T\). There are \(t-1\) ordinary extra cells beyond the base
stripe. Give the base C coordinate power \(4\) and the reserved B
coordinates powers

\[
p_b=a-2-b,\qquad0\le b<\rho.
\tag{18}
\]

Let the additional projected C columns have heights \(\lambda_c\), with
sum \(e\le t-1\). Give successive such columns the powers

\[
L_c=4+\sum_{v=1}^{c}\lambda_v.
\tag{19}
\]

All these powers are distinct, at least five, and at most \(t+3\le s+1\).
Every one is an actual inherited reserved power. Their product intervals
append consecutively to the base interval. The complete ordinary projection
therefore has degrees

\[
s+3,\ldots,a+e,
\qquad n=\rho+e.
\tag{20}
\]

This lies in the exact overflow range because \(e\le T-1\le s-3\).
All ordinary coefficients are nonzero. Section 4 gives a projection space
of dimension \(n\) and minimum node support \(a-n\).

The number of extra first-level ordinary cells is

\[
E=\gamma-1-n=t-1-e,\qquad \ell\le E+1\le t\le T.
\tag{21}
\]

Since \(a-n>E\), the same disjoint-node-set proof makes the \(\gamma-1\)
ordinary responses independent. In addition impose

\[
U\cap DU=0,\qquad
U\oplus D^2U\oplus\langle D^4\mathbf1\rangle\text{ direct}.
\tag{22}
\]

The choices \(\alpha_i=T^{3i}\) witness this nonempty open: the exponents
\(3i\), \(3i+2\), and \(4\) are pairwise distinct and below \(a\).
It intersects the ordinary independence open.

The actual star column is

\[
(0,0,-XD^2\mathbf1,0)^\mathsf T.
\tag{23}
\]

Its fourth row is zero because its radial inhomogeneity and its nonzero
mixed core-tail correction cancel. Formula (23) is not obtained by ignoring
that correction. With star coefficient \(\lambda\) and ordinary response
\(P\) in a space of dimension \(\gamma-1\), the actual system is

\[
XD^3v=XD^4v=X(v+P-\lambda D^2\mathbf1)=XD^2(v+P)=0.
\tag{24}
\]

The rank-stratum bounds are \(a+\gamma-1\) for rank four,
\(\gamma+\ell+6\) for ranks two or three, and \(2\ell+4\) for rank one.
Rank zero is empty by (22). Inequality (16) applies, and
\(2\ell+4\le2T+4<k\) follows from (17). Thus (24) is injective for
generic \(X\). Swapping the entire actual B and C factors proves the
C-star case.

## 7. Completion at one fixed tuple and unrestricted deformation

Every witness above has \(\operatorname{rank}X=k\), and its independent
first covectors lie in the actual \(\delta\)-dimensional annihilator of
the row span of \(X\). Extend them to a basis of that annihilator. A change
of first-factor basis transports the ordered mixed first factors to any
fixed ordered independent tuple and the selected covectors to the designated
coordinate covectors. It transports the actual pure factors at the same
time. Hence all invariant-plane witnesses belong to the same fixed mixed
star tuple.

In its projective Grassmannian of \(\gamma\)-planes, the locus of planes
missed by every admissible actual head is a closed invariant set: it is
the intersection of the appropriate augmented-minor vanishing loci. If it
were nonempty, the Borel fixed-point theorem would provide an invariant
plane, excluded by Sections 2–6. The bad locus is empty. This proves the
full universal detector property.

The Borel input is the same as in the frozen proof: Milne, *Algebraic
Groups*, corrected 2022 text, Corollary 17.3,
<https://www.jmilne.org/math/Books/iAG2022.pdf>.

The frozen unrestricted-deformation theorem now applies directly. Its
relative Grassmannian argument keeps the raw strip column count fixed and
allows the core-kernel dimension to drop. It transfers universal detection,
not a false assertion that one fixed head detects every plane.

The expected-core-rank hypotheses also hold. From (5),
\(k\le2a/5<s\) for \(s\ge24\); therefore \(k\le a\) and
\(k-1\le(s-1)^2\). The expected unrestricted core conormal dimension is

\[
Z(\gamma)=as^2-k(a+2s-2).
\]

It is much larger than \(\gamma\): since \(k\le s\),
\(Z(\gamma)\ge s(2s-1)(s-1)>2s>\gamma\) for \(s\ge24\).
Thus smaller subspaces extend to a \(\gamma\)-plane, with no vacuous
extension issue. The full detector open meets the expected-core-rank open.
This completes the theorem.

## 8. A separately useful linear-range star-stripe lemma

The stripe proof does not need Lemma 1. It remains valid whenever
\(t=\gamma-\rho\ge1\), and all the following numerical conditions hold:

\[
\begin{gathered}
\gamma<2s-1,\quad5\gamma\le3a,\quad t\le\rho-1,\quad3t-1<a,\\
3t+9<\rho,\qquad7t+13<3\rho.
\end{gathered}
\tag{25}
\]

The first two conditions give the invariant-plane classification and first
reserve. The next two make (19) and (22) valid. The final two are exactly
\(\gamma+t+6<2k\) and \(2t+4<k\), respectively. The support argument uses
only \(a>\gamma-1\), which follows from the displayed range.

For example, for \(a=2\rho+3\ge77\), every admissible
\(s\le\gamma\le3a/5\) satisfies (25). Indeed
\(5t\le\rho+9\), and \(\rho\ge37\) implies

\[
3t+9\le(3\rho+72)/5<\rho,\qquad
7t+13\le(7\rho+128)/5<3\rho.
\]

The slot and exponent inequalities follow immediately in the same range.
This proves full detection of every invariant plane containing a star stripe
up to that linear surplus cap. It is **not** a full universal detector
theorem there: the reserved-only projections beyond Lemma 1 remain an
additional obligation.

## 9. What remains for a linear surplus gain

The elementary reverse Ferrers placement requires an orientation with
\(w\ge n-\rho+1\). It fails for balanced diagrams when
\(n\) exceeds \(\rho\) by a fixed positive fraction. For example a square
\(q\times q\) with \(n=q^2\), \(\rho\sim5n/6\), has
\(w=q<n-\rho+1\) for large \(q\). This is a failure of that placement,
not evidence that an actual detector does not exist.

A sufficient next combinatorial lemma would assign distinct B and C offsets
in \(\{0,\ldots,\rho-1\}\) so that all selected cell sums are distinct,
all selected low-degree coefficients are nonzero, and the response space
has minimum node support exceeding \(E=\gamma-n\). Consecutive sums are
one sufficient way to obtain the support conclusion, but are not necessary.
For example, a bounded span of distinct sums leaves a correspondingly sized
zero-coefficient gap. A rectangular digit construction can improve the
placement for certain balanced shapes, but no proof for every Ferrers
diagram in the whole linear range is asserted here.

The theorem proved in Sections 1–7 strengthens the one-parity width tail
obtained from the same critical-count and unrestricted-stacking identities.
It does not by itself improve the opposite-parity \(\nu=3\) detector,
settle every width, or close the full Friedland parent problem.
