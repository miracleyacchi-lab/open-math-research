# Friedland square continuation: complete proof text

2026-12-08 JST. The six new mathematical components below are included
verbatim, followed by the complete previous proof. Their source files and
hashes are in PROOF_COMPONENTS.json. Historical component links retain
their original logical paths; SOURCE_MANIFEST.json and the full baseline
snapshot resolve the retained dependencies. The current original target
remains open. These new geometric arguments are not Lean verified.

The new uniform conclusion is the full nu=1 surplus cap gamma<=3a/5
for odd a>=97, giving one-parity critical tail M=5a^2/6+O(a), with the
stated additional opposite-parity intervals. Paired nu=3 receivers and
attainable-kernel/receiver-jet criteria are separate structural results.
They do not silently close the remaining universal-input or multi-active
receiver problems. See README.md and OPEN_TASKS.md for the exact scope.

<!-- BEGIN ROUND4 COMPONENT: ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md -->
# Linear surplus: generic actual reserved tails remove the Ferrers bottleneck

2026-12-08 JST. All vector spaces and varieties in this note are over
\(\mathbb C\). This is a mathematical proof, not a Lean-checked artifact.
The new ingredient is a bound for every matrix-rank stratum of the kernel
of an actual bilinear response. The resulting open condition supplies both
independence and the node-support property needed by the frozen incidence
argument. No unproved assertion about balanced additive labels is used.

## 1. Fixed inputs and the theorem

Write

\[
a=2s+1=2\rho+3,\qquad \rho=s-1,\qquad
\gamma=4k-a>0,\qquad \delta=a-k.
\]

The original assigned Friedland square parent is unchanged. This note
extends only its actual width-two universal-detector component. Its inputs
are the following frozen files, which are not edited:

| Input | SHA-256 |
|---|---|
| `next_round/geometry/HIGHER_OVERFLOW_FORMULA.md` | `9998dc413006487d662975a2415601de8f89fab796890e90b27b28eacb03c5c6` |
| `round3/geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md` | `349774b13813980149ed276519bf1f03bdb2f5e625d968ba4baea775b562efd8` |
| `next_round/root/OPENNESS_TRANSFER.md` | `3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24` |

**Theorem.** Suppose \(a\ge97\) is odd and

\[
0<\gamma=4k-a,\qquad 5\gamma\le3a.
\tag{1}
\]

For the fixed mixed star tuple with \(k\) independent first factors,
every \(\gamma\)-plane in the entire core conormal has an admissible
actual width-two head whose residual map is injective on that plane.
The same statement for every dimension \(d\le\gamma\) transfers to a
nonempty open set in the unrestricted mixed-core parameter space, and
this open intersects the expected-core-rank open.

Here “actual” means that all occurrences of a factor are the same factor
in the uneliminated tensor equations. In particular, the bilinear response
below is obtained from the actual interpolation functional and retains
the exceptional first-overflow constant. Both mixed core-tail correction
terms remain part of the underlying system.

The theorem includes equality \(5\gamma=3a\). The reserve inequality is
then \(\delta=\gamma\), which is sufficient. All incidence inequalities
used later remain strict. It does not by itself supply the opposite-parity
\(\nu=3\) construction or close every width of the assigned parent.

## 2. A general lemma for kernels of linear maps on tensor products

Let \(V,W\) have dimensions \(m,n\), and let
\(L:V\otimes W\to Z\) be linear. Let

\[
X=\mathbb P(V)\times\mathbb P(W)
\subset\mathbb P(V\otimes W),\qquad
B=X\cap\mathbb P(\ker L),\qquad b=\dim B.
\]

When \(B\) is empty, use \(b=-1\). Put

\[
c=m+n-b-2.
\tag{2}
\]

### Lemma 2.1: uniform fiber and matrix-rank bounds

For every \(z\in Z\), the variety

\[
\{(v,w)\in(V\setminus0)\times(W\setminus0):L(v\otimes w)=z\}
\]

has dimension at most \(b+2\). Consequently, on every nonempty
rank-\(r\) matrix orbit \(\mathcal O_r\subset V\otimes W\),

\[
\operatorname{codim}_{\mathcal O_r}(\ker L\cap\mathcal O_r)\ge c.
\tag{3}
\]

**Proof.** If \(z=0\), the rank-one tensors in that fiber form the
nonzero affine cone over \(B\), of dimension \(b+1\). Their nonzero
factorizations have one additional scalar parameter. This gives the
asserted bound \(b+2\); an empty base gives an empty zero fiber.

If \(z\ne0\), the projective rank-one fiber is the complement of the
base in

\[
X\cap\mathbb P\bigl(L^{-1}(\mathbb Cz)\bigr).
\]

The space \(\mathbb P(\ker L)\) is a hyperplane in
\(\mathbb P(L^{-1}(\mathbb Cz))\). Every positive-dimensional
projective component not contained in this hyperplane meets it in
dimension one less. That intersection lies in \(B\). Each such component
therefore has dimension at most \(b+1\); if the base is empty all
components are zero-dimensional. Fixing the nonzero value \(z\) fixes
the scale of the rank-one tensor, and factorizing it again contributes
one scalar parameter. The same bound \(b+2\) follows.

Parameterize rank-\(r\) tensors by pairs of independent ordered lists
\((v_1,\ldots,v_r)\), \((w_1,\ldots,w_r)\), with
\(A=\sum_i v_i\otimes w_i\). The parameter space is open in affine
space of dimension \(r(m+n)\); each fiber over a rank-\(r\) tensor is
\(\mathrm{GL}_r\), of dimension \(r^2\). Fix the first \(r-1\)
pairs. The last pair is nonzero and satisfies one equation

\[
L(v_r\otimes w_r)=-\sum_{i<r}L(v_i\otimes w_i).
\]

Its dimension is at most \(b+2\), even before imposing independence
from the preceding factors. Thus the inverse image of \(\ker L\) in
this parameter space has dimension at most
\((r-1)(m+n)+b+2=r(m+n)-c\). Subtracting the constant fiber dimension
\(r^2\) gives (3), because
\(\dim\mathcal O_r=r(m+n-r)\). \(\square\)

### Lemma 2.2: quotient outputs and generic changes of the two bases

Let \(D\subset Z\) have dimension at most \(E\), and let
\(L_D:V\otimes W\to Z/D\) be the quotient map. Its Segre base has
dimension at most \(b+E\), and hence

\[
\operatorname{codim}_{\mathcal O_r}
  (\ker L_D\cap\mathcal O_r)\ge c-E
\quad\text{for every }r.
\tag{4}
\]

If \(S\subset V\otimes W\) is a fixed vector subspace of dimension
\(d\le c-E\), then a nonempty Zariski open set of
\((g,h)\in\mathrm{GL}(V)\times\mathrm{GL}(W)\) satisfies

\[
L_D|_{(g\otimes h)S}\ \text{injective}.
\tag{5}
\]

**Proof.** Outside the original base, the new base maps into
\(\mathbb P(D)\), of dimension at most \(E-1\). By the projective
fiber estimate in Lemma 2.1, its dimension is at most
\((E-1)+(b+1)=b+E\). Its remaining components are in the original
base. For \(E=0\) the assertion is immediate. Apply Lemma 2.1 to
\(L_D\) to obtain (4).

Set \(G=\mathrm{GL}(V)\times\mathrm{GL}(W)\). On each rank-
\(r\) stratum, \(G\) acts transitively. For a fixed rank-\(r\)
point \([u]\in\mathbb P(S)\), the condition
\(L_D((g\otimes h)u)=0\) has codimension at least \(c-E\) in
\(G\). The incidence variety with the rank-\(r\) part of
\(\mathbb P(S)\) therefore has dimension at most

\[
\dim G+(d-1)-(c-E)\le\dim G-1.
\]

There are finitely many ranks. Their bad locus cannot fill \(G\).
Injectivity is an open minor condition, so its complement is a nonempty
open set. Finitely many choices of \(D\) can be imposed simultaneously
because \(G\) is irreducible. \(\square\)

These lemmas are proved here to make the use of projective fibers and
generic bases explicit. In particular, a generic-basis assertion is not
being inferred merely from the dimension of the full linear kernel.

## 3. The exact actual response and its Segre base

Let \(P_{\rho-1}\) denote the \(\rho\)-dimensional space of
polynomials of degree at most \(\rho-1\). Use the \(a\) distinct,
nonzero roots \(t_i\) of \(Q_a(T)=T^a+T-1\). The frozen overflow
calculation also proves that their squares are distinct. The inherited
reserved coordinate functions are

\[
T^{s+1+b}\quad(0\le b<\rho),\qquad
T^{3+z}\quad(0\le z<\rho),
\]

and the two star functions are \(T^3,T\). Define the bilinear map

\[
\mathcal R:P_{\rho-1}\times P_{\rho-1}\to\mathbb C^a
\]

by extending the actual monomial responses linearly. For \(b,z\) set
\(N=s+2+b+z\), \(L=3+z\), and

\[
c(b,L)=\left\lfloor\frac{L+(b\bmod2)}2\right\rfloor-1.
\]

The value \(\mathcal R(T^b,T^z)\) is evaluation at the nodes of
\(T^{-3}R_{b,z}(T)\), where the degree-less-than-\(a\) polynomial
representative is

\[
R_{b,z}(T)=
\begin{cases}
c(b,L)T^N,&b+z\le\rho-2,\\
\bigl(c(b,L)-\mathbf1_{s\ {\mathrm{odd}}}\bigr)T^{a-1}-1,
    &b+z=\rho-1,\\
\bigl(\lfloor s/2\rfloor-\lfloor b/2\rfloor\bigr)
T^{b+z-\rho}(1-T),&b+z\ge\rho.
\end{cases}
\tag{6}
\]

Equation (6) is the frozen actual functional, reduced using
\(T^a=1-T\). It is not ordinary polynomial multiplication. For example
\(\mathcal R(1,1)=0\), whereas the ordinary product is nonzero.

### Lemma 3.1: all nonzero decomposable zeros

Let

\[
A_0=\operatorname{span}\{T^b:0\le b\le\rho-2,\ b\text{ even}\},
\qquad e=\dim A_0=\lfloor\rho/2\rfloor.
\]

For nonzero \(B,C\in P_{\rho-1}\),

\[
\mathcal R(B,C)=0
\quad\Longleftrightarrow\quad
B\in A_0,\quad C\in\mathbb C^{\times}.
\tag{7}
\]

In particular, the Segre base is
\(\mathbb P(A_0)\times\{[1]\}\), of dimension \(e-1\).

**Proof.** Evaluation is injective on polynomials of degree less than
\(a\), and multiplication by the nonzero values \(t_i^{-3}\) is
invertible. It suffices to study the polynomial in (6) after bilinear
extension. Put \(d=\deg B\), \(f=\deg C\), \(q=d+f\).

If \(q\ge\rho\), the term at total degree \(q\) contributes, in
the low-degree output sector, a nonzero coefficient of
\(T^{q-\rho+1}\). The coefficient is minus the product of the two
leading coefficients times
\(\lfloor s/2\rfloor-\lfloor d/2\rfloor>0\). No smaller total
degree has that low output degree. All below-overflow monomials have
degrees at least \(s+2=\rho+3\); all overflow output degrees are at
most \(\rho-1\); the exceptional response contributes only its
constant and its separate degree \(a-1\). Thus wraparound cannot
cancel this leading low-degree coefficient.

If \(q=\rho-1\), there is no higher overflow, and the exceptional
constant is minus the nonzero product of the leading coefficients.
It cannot cancel with any below-overflow term. This case is also nonzero.

It remains that \(q\le\rho-2\). If \(f\ge1\), the leading
coefficient is nonzero because \(L=3+f\ge4\), hence
\(c(d,3+f)>0\). Therefore a zero requires \(f=0\). With \(C\)
constant, the below-overflow coefficient is zero for even \(b\) and
one for odd \(b\). The response vanishes exactly when \(B\) is even;
its degree is already at most \(\rho-2\). Conversely all those pairs
give zero directly in (6). This proves (7). \(\square\)

The positivity used here concerns the integer coefficient before
multiplication by arbitrary complex leading coefficients. It does not
assert an order or positivity for complex numbers.

## 4. Generic actual tails give independence after coordinate deletion

Let \(J\subset\{0,\ldots,\rho-1\}^2\) be any set of \(n\)
cells, and let \(S_J\subset P_{\rho-1}\otimes P_{\rho-1}\) be the
coordinate subspace spanned by those cells. Ferrers shape is not required
for this lemma. Let \(E\ge0\) satisfy

\[
n+E\le c_\rho,
\qquad c_\rho=2\rho-\lfloor\rho/2\rfloor-1.
\tag{8}
\]

Choose two ordered bases \(B_0,\ldots,B_{\rho-1}\) and
\(C_0,\ldots,C_{\rho-1}\) of \(P_{\rho-1}\). There is a nonempty
open set of such basis pairs for which the columns

\[
\{\mathcal R(B_j,C_l):(j,l)\in J\}
\tag{9}
\]

remain independent after deletion of any set of at most \(E\) node
coordinates.

Indeed, deleting a coordinate set is quotienting \(\mathbb C^a\) by
its coordinate subspace of dimension at most \(E\). Lemma 3.1 gives
\(b=e-1\), so (2) gives exactly \(c_\rho\). Lemma 2.2 applies
because \(\dim S_J=n\le c_\rho-E\). There are only finitely many
coordinate sets to delete, and their nonempty open conditions intersect.

Consequently, the span \(W_0\) of (9) has dimension \(n\), and every
nonzero vector of \(W_0\) has more than \(E\) nonzero node entries.
Every coordinate subspace from a subset of \(J\) has the same deletion
property.

These are permitted **actual** tails. Replace the reserved coordinate
functions by

\[
T^{s+1}B_j(T),\qquad T^3 C_l(T),
\tag{10}
\]

and retain the star functions \(T^3,T\). An invertible basis change
among reserved coordinates is an automorphism of the long factor fixing
its star mark. Applied to the uneliminated radial equations, it is an
invertible change of the corresponding reserved variables. It therefore
preserves their rank and their star-coordinate homogeneous relation.
The mixed corrections for a reserved-reserved covector still vanish,
because each such covector annihilates the appropriate star mark. By
bilinearity of the literal forcing terms, its scalar response is exactly
\(\mathcal R(B_j,C_l)\). Thus generic basis changes in Lemma 2.2 are
realized by actual factors; independent artificial matrix entries have
not been substituted.

## 5. All first levels of a reserved-only invariant plane

Take a reserved-only lower ideal \(I\) with \(\gamma\) cells, long
projection \(J\), \(n=|J|\), and \(E=\gamma-n\). Its level-zero
slice is all of \(J\); its higher slices \(J_i\) are subsets of
\(J\). The sum of their sizes is \(E\), and the number of nonempty
first levels satisfies

\[
\ell\le E+1.
\tag{11}
\]

Suppose first that \(n\ge\rho-1\), and put \(t=\gamma-\rho\).
Then \(t\ge-1\), \(E\le t+1\), and \(\ell\le t+2\). Since
\(\rho\ge47\), condition (1) implies (8):

\[
\gamma\le\frac{6\rho+9}{5}
<\frac{3\rho}{2}-1
\le c_\rho.
\tag{12}
\]

Use the actual bases in Section 4, and let \(W_i\subset W_0\) be the
response span of \(J_i\). Their dimensions equal the cell counts.
Successively choose disjoint coordinate sets \(S_i\), each of size
\(\dim W_i\), on which restriction of \(W_i\) is invertible.
This is possible because the previously selected coordinates number at
most \(E\), and deleting them preserves rank. Set
\(\alpha_0=\mathbf1\), and let \(\alpha_i\) be the indicator of
\(S_i\). Then

\[
F=W_0\oplus\bigoplus_{i>0}\operatorname{diag}(\alpha_i)W_i
\tag{13}
\]

is a direct sum of dimension \(\gamma\). To see this, restrict a
relation to the complement of the union of the \(S_i\). The total
deleted set has size \(E\), so its \(W_0\) term must vanish. The
individual \(S_i\) then kill each remaining term separately.

Full column independence in (13) is thus a nonempty open condition on
the first covectors with \(\alpha_0=\mathbf1\). Independently the
conditions

\[
\dim U=\ell,\qquad U\cap DU=U\cap D^2U=0,
\quad U=\langle\alpha_0,\ldots,\alpha_{\ell-1}\rangle,
\quad D=\operatorname{diag}(t_i),
\tag{14}
\]

form a nonempty open set: use \(\alpha_i=(t_j^{3i})_j\) as a witness.
All its needed exponents are distinct and at most
\(3\ell-1\le3t+5<a\). The two nonempty opens intersect in the
irreducible affine first-covector parameter space. Fix covectors in their
intersection.

If instead \(n\le\rho-2=s-3\), use the frozen ordinary groups and
hierarchical scaling proof, as in Section 4 of the square-root note.
Its coefficient range depends on the projection size \(n\), and its
surplus hypothesis is exactly \(5\gamma\le3a\). It handles all
first levels of the ideal even when \(E\) is large. Thus no unproved
incidence estimate for large \(\ell\) is required here.

## 6. The strict actual incidence inequalities

For the large-projection case, choose the \(k\) rows of \(X\)
generically in \(U^\perp\). The homogeneous matrix and augmented
equations are the same actual matrices as in the frozen proof:

\[
H_X=[XD^3;XD^4;X;XD^2],
\]

\[
XD^3v=XD^4v=X(v+P)=XD^2(v+P)=0,
\qquad (v,P)\in\mathbb C^a\oplus F.
\tag{15}
\]

The projective dimensions of unknown strata of rank \(r\), modulo
\(U\), satisfy the frozen bounds

| \(r\) | Dimension bound |
|---:|---:|
| 4 | \(a+\gamma-1\) |
| 2 or 3 | \(\gamma+\ell+6\) |
| 1 | \(2\ell+3\) |
| 0 | empty |

Each rank-\(r\) point imposes \(kr\) independent conditions on the
ordered rows of \(X\). Rank four is strict because
\(a+\gamma-1<4k=a+\gamma\). For the other ranks, (1) says
\(5t\le\rho+9\), and \(\rho\ge47\) gives

\[
3t+13\le\frac{3\rho+92}{5}<\rho,
\qquad
7t+25\le\frac{7\rho+188}{5}<3\rho.
\tag{16}
\]

Together with \(\ell\le t+2\), these are exactly sufficient for

\[
\gamma+\ell+6<2k,
\qquad 2\ell+3<k.
\tag{17}
\]

The exponent inequality used in (14) follows from the same cap:

\[
3t+5\le\frac{3\rho+52}{5}<2\rho+3=a.
\]

Therefore all incidence dimensions are smaller than their row
codimensions. Generic actual \(X\) makes (15) injective. Its augmented
matrix is square, of size \(a+\gamma=4k\); injectivity also forces
\(\operatorname{rank}X=k\). The first reserve is available because
\(\delta=(3a-\gamma)/4\ge\gamma\ge\ell\).

## 7. Completion of the full universal statement

Under (1), \(\delta\ge\gamma\) and \(\gamma<2s-1\). The frozen
Borel classification therefore leaves precisely reserved-only lower
ideals and one-star-stripe ideals, up to swapping the long factors.
Sections 4–6 handle every reserved-only ideal. The linear-range stripe
lemma in Section 8 of the frozen square-root note already handles every
star-stripe ideal for \(a\ge77\) and the same cap (1).

As in the frozen proof, transport the independent mixed first factors
and the selected independent annihilator covectors to one fixed ordered
mixed tuple, while transporting the actual pure factors as well. The
long-coordinate basis changes in (10) fix the mixed star marks. Thus
all invariant-plane witnesses lie in the actual family over that same
fixed mixed tuple.

The locus of \(\gamma\)-planes missed by every admissible actual head
is closed and Borel invariant in the projective Grassmannian. If it were
nonempty, the Borel fixed-point theorem would produce one of the invariant
planes just excluded. Hence it is empty. This uses the same Borel
fixed-point theorem already pinned in the frozen note: Milne,
*Algebraic Groups*, corrected 2022 text, Corollary 17.3,
<https://www.jmilne.org/math/Books/iAG2022.pdf>.

Finally apply the frozen unrestricted-deformation theorem, with its
fixed raw strip column count and proper relative-Grassmannian bad locus.
It transfers universal detection to an open set of unrestricted mixed
tuples. This is a statement that each target subspace admits an actual
head; it does not assert that a single head detects all subspaces.

The expected-core hypotheses hold since
\(k=(a+\gamma)/4\le2a/5<s\), and hence
\(k\le a\), \(k-1\le(s-1)^2\). The expected core conormal dimension
is

\[
Z(\gamma)=as^2-k(a+2s-2).
\]

It satisfies
\(Z(\gamma)\ge s(2s-1)(s-1)>2s>\gamma\), so a subspace of dimension
\(d\le\gamma\) can be extended to a \(\gamma\)-plane. The universal
detector open intersects the expected-core-rank open. This proves the
theorem of Section 1.

## 8. Scope of verification

The dimension arguments and the highest-degree proof of (7) establish
the uniform statements. Finite computational checks are controls for the
response formula, arithmetic, covariance, and literal matrices. They
cannot substitute for the all-dimensional proof, nor for the remaining
\(\nu=3\) or smaller-width obligations of the original parent.

`check_linear_surplus.py` and `LINEAR_SURPLUS_CHECKS.json` record:

* 645 actual monomial responses for \(3\le\rho\le12\), recomputed
  independently from the remainder recurrence modulo \(Q_a(X)/(X-t)\);
* all 8,008,850 pairs of projective coefficient vectors over
  \(\mathbb F_7\), for \(\rho=3,4,5\), confirming exactly the
  decomposable zero set in (7) for the polynomial coefficient map;
* the worst admissible surplus at every
  \(47\le\rho\le200000\), totaling 199,954 arithmetic controls;
* three literal finite-field systems, with arbitrary integer nodes and
  generic invertible reserved-coordinate basis changes, without assuming
  the sparse-root response formula in constructing those systems.

The literal controls use \(\mathbb F_{1000003}\). They retain all
\(a(a-1)\) radial equations and both mixed correction formulas, which
vanish on the tested reserved-reserved covectors. Their results are:

| \(a\) | \(\gamma\) | Ferrers row lengths | Higher first cells | Homogeneous / augmented rank |
|---:|---:|---|---:|---:|
| 97 | 55 | \((8,8,8,8,8,8,7)\) | 0 | \(97/152\) |
| 105 | 63 | \((8,8,8,8,8,8,8,5)\) | 2 | \(105/168\) |
| 105 | 63 | \((25,25)\) | 13 | \(105/168\) |

The old reverse-Ferrers placement fails in both orientations in the first
two rows. The last two rows test equality \(5\gamma=3a\); the last
row also uses the maximum \(\ell=t+2=14\) first levels allowed by the
large-projection estimate. The script records exact seeds and hashes of
all factor data, so these finite witnesses are reproducible.

Exact copies of the five directly read frozen inputs are in `sources/`;
their hashes are checked before the controls run. The bundled copies are
preferred by the script, so these controls can be replayed without the
original workspace paths.
<!-- END ROUND4 COMPONENT: ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md -->

<!-- BEGIN ROUND4 COMPONENT: root/LINEAR_CRITICAL_TAIL.md -->
# Exact critical square tail from the linear surplus theorem

2026-12-08 JST. This is a mathematical continuation of the frozen square-root
tail, not a Lean verification or a solution of the whole assigned parent.
All spaces are over the complex numbers. The new geometric input is
`../ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md`; its proof and scope must be
read together with this arithmetic corollary.

## 1. Predicate, exact point count, and the new threshold

For integers `a,m,r`, write \(\operatorname{Spans}(a,m,r)\) if there are
fixed triples \((x_t,y_t,z_t)\in\mathbb C^a\times\mathbb C^m\times\mathbb C^m\)
for \(1\le t\le r\) such that

\[
\sum_{t=1}^r\bigl(
\mathbb C^a\otimes y_t\otimes z_t+
x_t\otimes\mathbb C^m\otimes z_t+
x_t\otimes y_t\otimes\mathbb C^m\bigr)
=\mathbb C^a\otimes\mathbb C^m\otimes\mathbb C^m. \tag{1}
\]

The factors are chosen before the tensor represented by the tangent sum.
In particular, (1) retains all three original arms. Define

\[
a=2s+1\ge97,\qquad C=a(a-2)^2,\qquad
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\]
\[
G=4\left\lfloor\frac{2a}{5}\right\rfloor-a,
\qquad
Z(g)=as^2-\frac{a+g}{4}(2a-3),
\]
\[
\Theta(g)=\frac{C}{2g}-\frac{a-2}{2},\qquad
M(g)=s+2\left\lceil\frac{Z(g)}{g}\right\rceil. \tag{2}
\]

Here \(g\) is a positive integer satisfying \(g\equiv-a\pmod4\).
The value \(G\) is the largest such integer with \(5G\le3a\): writing
\(g=4k-a\), this inequality is exactly \(k\le2a/5\).

**Theorem 1.** For every odd \(a\ge97\) and every integer

\[
\boxed{m\ge M(G),\qquad m\equiv s\pmod2,} \tag{3}
\]

\(\operatorname{Spans}(a,m,R_a(m))\) holds. Its factors can be chosen
in the original integer grid \(\{0,\ldots,2am^2\}\).

This is a uniform theorem for all the stated dimensions, including every
ceiling carry of the critical point count. It is not an assertion about
only a fixed remainder or a numerical sample.

## 2. Proof with the current critical remainder

For the width in (3) put

\[
q=(m-s)/2,\quad r=R_a(m),\quad k=r-aq,\quad
\gamma=4k-a,\quad D=a+2m-2,\quad\sigma=rD-am^2.
\]

Exact expansion, before any estimates, gives

\[
0\le\sigma<D,\qquad \gamma D=C+4\sigma,
\qquad 4Z(g)=C-g(2a-3). \tag{4}
\]

Consequently \(\gamma\) is the smallest integer of residue \(-a\pmod4\)
which is at least \(C/D\), and it is positive. The last identity in (4)
also shows that \(M(g)\) is the least integer of parity \(s\) at least
\(\Theta(g)\). Thus \(m\ge M(G)\) implies \(D\ge C/G\), and

\[
0<\gamma\le G,\qquad 5\gamma\le3a. \tag{5}
\]

Apply the new full universal detector at this actual value of \(\gamma\).
Its unrestricted mixed-core deformation intersects the expected-rank open.
Indeed \(k\le2a/5\), so the frozen expected-core hypotheses
\(k\le a\), \(k-1\le(s-1)^2\) hold. The core conormal has dimension
\(Z(\gamma)\). Each of the \(q\) actual width-two heads removes
\(\min(\gamma,\text{current conormal dimension})\) dimensions. The exact
remaining budget is

\[
q\gamma-Z(\gamma)=r(a+2m-2)-am^2=\sigma\ge0. \tag{6}
\]

Therefore the final conormal is zero. Finite head and cross-head determinant
conditions can be imposed simultaneously on the common actual parameter
space, by the frozen reconstruction and common-open argument. This proves
(1) at exactly \(r=R_a(m)\).

When a ceiling carry occurs, \(\gamma\) changes and (5) selects another
proved detector. No surplus point is deleted and no old detector is held
fixed beyond its valid interval.

## 3. Explicit size of the improvement

Since \(G=3a/5+O(1)\), equation (2) gives

\[
\boxed{M(G)=\frac56a^2+O(a).} \tag{7}
\]

There is a useful uniform bound with no asymptotic notation. The residue
\(2a\bmod5\) lies between zero and four, so
\(2G\ge(6a-32)/5>0\). Since parity rounding is strictly less than two,

\[
M(G)<\frac{5a(a-2)^2}{6a-32}-\frac{a-2}{2}+2.
\tag{8}
\]

Polynomial division gives

\[
\frac{5a(a-2)^2}{6a-32}-\frac{a-2}{2}
=\frac56a^2+\frac{11}{18}a+\frac{277}{27}
 +\frac{4000}{27(3a-16)}
<\frac56a^2+\frac{11}{18}a+11
\]

for \(a>72\). In particular every width of parity \(s\) with

\[
m\ge\left\lceil\frac56a^2+\frac{11}{18}a+13\right\rceil
\tag{9}
\]

is covered. The exact threshold (2) is usually smaller.

For comparison, the frozen square-root theorem gave
\(a^2-\sqrt2\,a^{3/2}+O(a)\) for this same parity. The new theorem
changes its leading quadratic coefficient from one to \(5/6\).

| \(a\) | previous cap | new \(G\) | previous threshold | new \(M(G)\) | covered parity |
|---:|---:|---:|---:|---:|---|
|97|51|55|8536|7912|even|
|99|53|57|8741|8123|odd|
|101|55|59|8950|8340|even|
|129|71|75|14590|13808|even|
|201|107|119|37096|33346|even|
|501|263|299|236918|208362|even|
|1001|519|599|961928|833390|even|
|10001|5067|5999|98662852|83333890|even|

These are exact evaluations of the proved formulas. They are not the
evidence used to infer the infinite family.

## 4. Opposite-parity widths and contiguous intervals

**Theorem 2.** If \(m\ge M(G)\), \(m\not\equiv s\pmod2\), and

\[
R_a(m)-R_a(m-1)=s+1, \tag{10}
\]

then \(\operatorname{Spans}(a,m,R_a(m))\) also holds.

Put \(u=m-1=s+2q\), \(r=R_a(u)=aq+k\). Since \(G\le3a/5\),

\[
q\ge\frac{Z(G)}G\ge
\frac{5(a-2)^2}{12}-\frac{2a-3}{4}>s^2. \tag{11}
\]

The final strict difference is \((a^2-10a+13)/6>0\). The frozen exact
width-one border with \(l=s+1\) requires
\(2r\ge(a-l)(2u-l+1)\); its excess is

\[
2r-s(2u-s)=2q+2k-s^2>0. \tag{12}
\]

Gluing to the already proved source gives exactly \(r+s+1=R_a(m)\)
points by (10). The nonempty rank opens for the source and this border
are on the same actual factor space.

For completeness the two possible critical increments are precisely
\(s,s+1\). Indeed \(D_u=a+2u-2>a^2-2\), and

\[
\frac{a(u+1)^2}{D_u+2}-\frac{au^2}{D_u}
=\frac a2-\frac{C}{2D_u(D_u+2)}\in(s,s+1). \tag{13}
\]

For any admissible \(2<g\le G\), Theorems 1 and 2 imply every integer
width in the contiguous interval

\[
\boxed{M(g)\le m<\Theta(g-2).} \tag{14}
\]

The parity-\(s\) widths follow from Theorem 1. At an opposite-parity
width in (14), its current \(\nu=3\) remainder is the smallest integer
of residue \(a\pmod4\) at least \(C/(a+2m-2)\). It exceeds \(g-2\)
and is therefore at least \(g+2\). The source remainder at \(m-1\)
is at most \(g\); (13) makes the target remainder either the source
plus two or the source minus two. Only source \(g\), target \(g+2\)
is possible. This is exactly the larger increment in (10).

For the top interval the inclusive integer upper endpoint is
\(\lceil\Theta(G-2)\rceil-1\). Examples are
\(7912\le m\le8211\) at \(a=97\),
\(8340\le m\le8633\) at \(a=101\), and
\(833390\le m\le836183\) at \(a=1001\).
The strict upper endpoint in (14) is essential; equality can produce the
smaller increment, which this border does not cover.

The old \(\nu=3\) detector and the frozen both-parity tail remain valid.
Equation (7) is a complete tail for one parity, together with the extra
opposite-parity intervals (14); it is not a complete both-parity tail.

## 5. Original bounded factors and unresolved scope

Let \(N=am^2\). A surjective original tangent matrix has a nonzero
\(N\)-square minor. Every entry is a product of two factor coordinates,
so this one minor has degree at most \(2N\) in each variable. Repeated
univariate interpolation over \(\mathbb C\) implies that it is nonzero
at some point of \(\{0,\ldots,2N\}^v\). The same fixed factors in
that grid give (1). This step uses one original tangent minor; a product
of all auxiliary determinants would have an irrelevant larger degree.

The quantifiers are therefore exactly

\[
\begin{gathered}
\exists x:\operatorname{Fin}(r)\to\operatorname{Fin}(a)
                    \to\operatorname{Fin}(2N+1),\\
\exists y,z:\operatorname{Fin}(r)\to\operatorname{Fin}(m)
                    \to\operatorname{Fin}(2N+1),\\
\forall T\in\mathbb C^{a\times m\times m}\quad
\exists u:\operatorname{Fin}(r)\to\mathbb C^a,\quad
\exists v,w:\operatorname{Fin}(r)\to\mathbb C^m.
\end{gathered}
\]

with the original three-arm identity and exactly \(R_a(m)\) points, as
in assigned source Git blob `bc73a94c5ea4f7cc354ad490763be63b21276e26`.

Still unresolved here are the remaining smaller widths for unbounded odd
\(a\), and opposite-parity widths whose critical increment is \(s\)
and whose remainder exceeds the retained \(\nu=3\) cap. The new paired
nonzero-tail blocks are useful components toward that latter obligation;
their homogeneous and local-response theorems do not yet supply detection
of every large projected ideal. The entire assigned parent remains open.

## 6. Frozen dependencies and checks

The exact border source has original Git blob
`90486327b5579ad4a636ad67c55373fa6623e8bb` and is preserved in the baseline.
The preceding arithmetic proof is
`round3/root/SQRT_TAIL_AND_BORDER_BANDS.md`, SHA-256
`52f0cee8e81bf45f893e372c8bc79182d56267eee055ec21c27fefb0e448aca2`.
The unrestricted-core theorem is the pinned `OPENNESS_TRANSFER.md` in
the baseline. The accepted common-parameter source PR186099, including
its author attribution and license, is also preserved there. It supplies
finite simultaneous rank opens after individual nonvanishing has been
proved; it is not being used to assert a missing universal determinant.

`check_linear_tail.py` uses exact integer and rational arithmetic to check
the new cap, equality residues, threshold minimality, current critical
remainders, larger-increment border budgets, and strict interval endpoints.
The proof of the uniform theorem is Sections 1–5, not extrapolation from
those finite controls.
<!-- END ROUND4 COMPONENT: root/LINEAR_CRITICAL_TAIL.md -->

<!-- BEGIN ROUND4 COMPONENT: nu3/NONZERO_TAIL_PAIRED_REDUCTION.md -->
# Nonzero-tail paired nu3 reduction and its precise remaining obligation

2026-12-08 JST. This note is a symbolic derivation in characteristic zero.
It does not claim a full-surplus universal nu3 detector theorem, a solution
of the assigned Friedland parent, or a Lean verification. The new paired
family removes the specific homogeneous failure of the frozen zero-E-tail
lift. The accompanying scalar receiver theorem is proved separately in
`GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md`.

## 1. Definitions and the actual equations

Put a=2s+1, h=s+1, rho=s-1, and L=s+1. Assume s>=4. There are a pure
points with first factors forming a basis and long factors

    y_i=(1,t_i,Y_i),  z_i=(1,t_i^2,Z_i).

The nonzero nodes have distinct values and distinct squares. The two core
spaces have rho reserved coordinates and two special coordinates denoted
0=star and 1=E. Use the following **actual pure tails**:

    Y_reserved = (t^(s+1),...,t^(2s-1)),  Y_0=t^3, Y_1=t^2;
    Z_reserved = (t^3,...,t^(s+1)),       Z_0=t,   Z_1=t^(s+2).

In particular both new E tails are nonzero. The E tail in Y is not a
linear combination of its first two head coordinates and its old tails;
the same holds for the new Z tail. This is not a change of core
coordinates that reduces to the old zero-tail construction.

For a scalar core bilinear form F_i, the exact strip representation is

    H_i(y,z)=F_i(y'-y_0Y_i,z'-z_0Z_i)
      +(y_1-t_i y_0)p_i(z'-z_0Z_i)
      +(z_1-t_i^2 z_0)q_i(y'-y_0Y_i)
      +c_i(y_1-t_i y_0)(z_1-t_i^2 z_0).

This is the frozen representation in
`../../next_round/geometry/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`,
Sections 2 and 5, original Git blob
`4de8cff192e6416b8e4f0ffe8ad3154809bb13c4`.
For j!=i the remaining pure radial equation, after clearing denominators,
is

    (t_j-t_i)p_i(Z_j-Z_i)
      +(t_j^2-t_i^2)q_i(Y_j-Y_i)
      +(t_j-t_i)(t_j^2-t_i^2)c_i
      =-F_i(Y_j-Y_i,Z_j-Z_i).                         (1)

All mixed core tangents are retained. They are not replaced by freely
chosen residual functionals.

## 2. Exact radial elimination with the new tails

Fix i, write t=t_i, and let D_t f(T)=(f(T)-f(t))/(T-t). Dividing (1)
by (t_j-t)^2 gives

    p_i(D_t Z(T))+(T+t)q_i(D_t Y(T))+(T+t)c_i
      =-F_i(D_t Y(T),D_t Z(T)),  T=t_j.               (2)

The reserved strip and corner columns consist of

    T+t;
    D_t T^r,                  r=3,...,s+1;
    (T+t)D_t T^r,            r=s+1,...,2s-1.

Their distinct leading degrees are 1,...,2s-1. They are independent in
the 2s-dimensional space of polynomials of degree at most 2s-1, and
evaluation at the 2s other nodes is an isomorphism. Their annihilator is
the functional ell_t normalized by ell_t(1)=1. Direct successive
substitution gives

    ell_t(T^0)=1, ell_t(T)=-t;
    ell_t(T^m)=0,                          2<=m<=s;
    ell_t(T^m)=(-1)^(m-s-1)t^m,             s+1<=m<=2s-1.       (3)

For example the Z columns force the zero range, and the Y columns then
give the alternating recurrence beginning ell_t(T^(s+1))=t^(s+1).
For the four special strip columns, (3) gives, respectively,

    ell_t(D_t T)=1,
    ell_t(D_t T^(s+2))=t^(s+1),
    ell_t((T+t)D_t T^3)=-t^3,
    ell_t((T+t)D_t T^2)=-t^2.                       (4)

Let Q_i(T)=product_{j!=i}(T-t_j). When the right side of (2) has degree
greater than 2s-1, reduce it modulo Q_i before applying ell_t. Define

    g_i(F)=ell_(t_i)(F_i(D_(t_i)Y(T),D_(t_i)Z(T)) mod Q_i(T)). (5)

This definition includes interpolation overflow exactly. No claimed
monomial formula is being used outside its valid range.

Write p_e=(p_i(e))_i and q_e=(q_i(e))_i, and D=diag(t_i). Equations
(2)--(5) prove the exact remaining radial relation

    p_0+D^L p_1-D^3 q_0-D^2 q_1=-g(F).               (6)

Since the coefficient of p_0 is the identity, the full radial system has
rank a(a-1) and leaves 3a homogeneous strip variables. This is an exact
calculation with the original radial equations.

## 3. Paired mixed points and the quotient detector

Choose u independent first rows x_j, collected in X. Use the following
2u actual mixed points:

    (x_j,e_0,e_0), (x_j,e_1,e_1),  j=1,...,u.         (7)

The mixed long support consists of the same two lines in every head.
The surplus is

    gamma=4(2u)-3a=8u-3a.

For e=0,1 put

    (c_e(F))_i=F_i(Y_i,e_e),
    (b_e(F))_i=F_i(e_e,Z_i).

The four mixed head equations for each actual point in (7) are exactly

    Xp_e=0,     XDp_e=-Xc_e(F);
    Xq_e=0,    XD^2q_e=-Xb_e(F).                     (8)

Both core-tail corrections are present. They disappear only on particular
reserved tensor sectors where the contractions themselves vanish.

Assume P=[X;XD] and Q=[X;XD^2] have row rank 2u. Let Kp=ker P and
Kq=ker Q. Choose any particular solutions p_e^0,q_e^0 of (8). Define

    R: Kp direct_sum Kp direct_sum Kq direct_sum Kq -> C^a,
    R(v_0,v_1,w_0,w_1)=v_0+D^L v_1-D^3 w_0-D^2 w_1.       (9)

Then:

* The actual homogeneous head map is injective if and only if R is
  injective.
* If it is injective, im R has dimension 4(a-2u)=a-gamma, and the actual
  residual space is canonically the gamma-dimensional quotient C^a/im R.
* The residual column of F is the quotient class

    [g(F)+p_0^0+D^L p_1^0-D^3q_0^0-D^2q_1^0].        (10)

Changing particular solutions changes the expression inside brackets by
an element of im R. Thus (10) is well defined.

This is the useful replacement for the old two separate E-strip square
matrices. The new E variables genuinely couple to the star variables
through D^L and D^2 in (6).

## 4. Reserved scalar inputs and the exact scope of the receiver theorem

For F_i=alpha_i beta chi with beta,chi both reserved, the corrections in
(8) vanish. If beta has tail T^(s+1+b), chi has tail T^l, and

    b>=0, l>=4, b+l<=s,

the inherited divided-difference calculation, or a direct substitution
in (3), gives

    g(F)=c(b,l) D^n alpha,
    n=s+b+l-1=L+b+l-2,
    c(b,l)=floor((l+(b mod 2))/2)-1 >0.               (11)

Consequently n>=L+2. The scalar receiver proved in the companion note
is an actual detector for every input to which (11) applies.

The largest possible degree in this no-overflow calculation is 2s-1.
There are only s-3 consecutive nonzero degrees beginning at L+2. A
Ferrers projection with more than s-3 cells is not covered merely by
the local receiver theorem. Formula (5), not (11), is then the required
actual response. In particular it would be incorrect to infer a full
nu3 universal cap 5a/9 from the new surplus-5 receiver.

## 5. The common first reserve and the finite fixed-plane classification

Let U=span{x_j} in the first primal space and W=ann(U), of dimension
delta=a-u. If delta>=gamma, the paired family has a common first reserve
large enough for the usual small-plane fixed-point reduction. The
inequality is equivalent to

    9u<=4a, or gamma<=5a/9.                          (12)

The first core arms impose F(A,e_0,e_0)=F(A,e_1,e_1)=0. Inside
W tensor B* tensor C*, the mixed long-arm conditions are automatic, so
the two corresponding special diagonal coordinate sectors are excluded.

For precision, the connected solvable stabilizer used here has:

* a triangular group on W and first-space unipotents sending each first
  covector outside W to an arbitrary covector in W;
* in each long dual space, a triangular group on the rho-dimensional
  reserved subspace, independent scaling of e_0^*,e_1^*, and unipotents
  adding arbitrary reserved covectors to either special covector.

These transformations preserve the individual mixed long lines and the
mixed tangent span. If an invariant d-plane, d<=gamma<=delta, contained
a component outside W, the first unipotents would generate delta
independent reserved first covectors with that same long component,
in addition to a vector outside W. Its dimension would be at least
delta+1, a contradiction. Thus it lies inside W tensor B* tensor C*.

The independent diagonal tori have distinct weights on coordinate tensor
lines. Therefore every fixed plane is a coordinate plane. Its coordinate
set is a lower ideal in the product of:

1. the chain of delta first-reserve coordinates;
2. a chain of rho B-reserved coordinates below two incomparable special
   B coordinates;
3. the analogous C poset.

The cells (B=e_0,C=e_0) and (B=e_1,C=e_1) are excluded by the first
core arms. This is a finite coordinate-ideal classification; there is no
continuous family of unidentified special-line subspaces.

If d<=gamma<2rho+1, every special cell has first index zero and the
opposite long index zero: increasing either index forces at least
2rho+2 cells in its lower closure. A B-special cell and a C-special cell
together force at least 2rho+1 cells, so cannot coexist. Up to exchanging
the two long factors, there are zero, one, or two special cells,

    (0,e_0,0), (0,e_1,0),

together with a reserved lower ideal. If there is a special cell, that
reserved ideal contains the complete rho-cell B row at first index zero
and C index zero. Exchanging the two long factors preserves the actual
paired mixed points, so it is allowed for this classification.

This paragraph classifies the fixed planes; it does not claim they have
all been detected. The standard projective fixed-point argument still
requires the detector condition on every one of these planes.

## 6. Isolated special source columns, including the core-tail cancellation

Choose the reserved C coordinate C0 with pure tail T^l, where
3<=l<=s-1. Let alpha belong to W. For B-special tensor alpha e_e^* C0,
direct substitution in (3) gives

    g=-D^(l+1)alpha for e=0,
    g=-D^l alpha     for e=1.                        (13)

The only nonzero mixed correction is b_e=D^l alpha. Replace the
corresponding q_e by qbar_e=q_e+D^(l-2)alpha. In the new variables
the radial relation is homogeneous and the only forcing is

    Xqbar_e=XD^(l-2)alpha,  XD^2 qbar_e=0.             (14)

The cancellation in (13)--(14) uses the actual core-tail correction;
omitting it gives the wrong source.

For l=3, the map XD:W->C^u is onto because [X;XD] has rank 2u. For
l=4, which in this displayed range requires s>=5, the map XD^2 is onto
for the same reason using Q. Hence the images
of the isolated star and E source maps in the quotient are respectively

    pi D^3 ker(XD^2)=pi D W,
    pi D^2 ker(XD^2)=pi W.                           (15)

The five-slice geometric receiver has nonzero one-dimensional images for
both maps, as checked symbolically in the companion note. Thus it can
detect either isolated special source. For l=3 their scaling weights are
4 and 3; for l=4 they are 5 and 4.

This **does not** prove detection of the complete fixed stripe plane.
Such a plane also contains a rho-cell reserved row, already larger than
the old s-3 projection allowance. Moreover choosing l=3 makes some
ordinary reserved scalar coefficients zero. Choosing l=4 avoids that
immediate alternating zero pattern but does not remove interpolation
overflow. This distinction is essential.

## 7. What is proved, and what remains

Proved here: an actual nonzero-tail nu3 reduction, a genuine homogeneous
coupling mechanism, an exact finite classification for the paired mixed
support, and the correct isolated special source maps. The companion
note proves uniform 5-, 7-, and 9-slice scalar receivers and all their
local first-index multiplicity patterns. These statements hold for all
global integer L>=5, not just a finite rank sample.

The remaining full-surplus obligation is to show that actual responses
(5), with the needed coordinate choices, simultaneously detect every
reserved fixed ideal and every accompanying reserved stripe row beyond
the old projection range. Scalar receiver admissibility alone does not
give this. Only after that step would fixed-ambient openness and the
frozen cross-head reconstruction yield an enlarged opposite-parity
critical-rank tail.

## Sources and provenance

* Raw actual model: frozen `next_round/geometry/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`,
  original Git blob `4de8cff192e6416b8e4f0ffe8ad3154809bb13c4`.
* Previous star coefficient and zero-E-tail lift:
  `next_round/geometry/sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`,
  original Git blob `52fb2523512efc953fce06af485ef3be0426ccae`.
* Construction-specific failure being repaired:
  `round3/geometry/NU3_TRANSFER_LIMITS.md`, SHA256
  `7770b597808381e515b479e42016bddfb2421d4227f4d7278b9daaa2a677c0be`.
* Literal independent control in this directory:
  `experiment_pair_gadget.py` and `PAIR_GADGET_EXPERIMENT.json`.
  Its finite controls are not used to extrapolate the symbolic theorems.

<!-- END ROUND4 COMPONENT: nu3/NONZERO_TAIL_PAIRED_REDUCTION.md -->

<!-- BEGIN ROUND4 COMPONENT: nu3/GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md -->
# Uniform geometric paired scalar receivers

2026-12-08 JST. These are exact characteristic-zero linear-algebra theorems
for the actual nonzero-tail reduction in `NONZERO_TAIL_PAIRED_REDUCTION.md`.
They prove homogeneous admissibility and a uniform scalar-input receiver.
They do **not** assert that every high-projection core plane has the needed
scalar inputs. The distinction is recorded in Section 8.

The geometric-node homogeneous/scalar idea was independently developed by
the parent agent in this round; the support minors below complete all local
first-index multiplicity patterns and the five/seven-slice blocks.

## 1. The chain blocks and their two exact kernels

Let u be 2, 3, or 4, and b=2u+1. The block has b first slices, 2u actual
paired mixed points, and surplus d=4(2u)-3b=2u-3, respectively

    (b,number of marks,d) = (5,4,1), (7,6,3), (9,8,5).

Choose nodes t_i=2^i, i=1,...,b. Row j=0,...,u-1 of X has entries one
in positions 2j+1,2j+2,2j+3 and zero elsewhere. Every row is used twice,
with long factors (star,star) and (E,E). Put D=diag(t_i).

The matrices P=[X;XD] and Q=[X;XD^2] have rank 2u and one-dimensional
kernels generated by v and w. For j in the indicated index ranges,

    v_(2j+1)=2^(-j),        v_(2j+2)=-3*2^(-j-1);
    w_(2j+1)=2^(-2j),       w_(2j+2)=-5*2^(-2j-2).       (1)

Indeed the two equations on one consecutive triple determine the even
entry and the next odd entry from the preceding odd entry. The successive
odd multipliers are 1/2 for P and 1/4 for Q, proving both the displayed
kernels and the row ranks.

For a global integer L=s+1>=4, let

    C_L=[v, D^L v, D^3 w, D^2 w].                    (2)

Its column space is exactly the image of R in the actual reduction; the
signs of the last two columns have no effect on that image. Write
V_L=C^b/im C_L and pi:C^b->V_L.

## 2. Uniform homogeneous admissibility

Put z=2^L. The determinant on rows 1,2,3,4 of (2) is

    -84 z(z-1)(7z^2-68z+80).                         (3)

For L>=4, z>=16 and 7z^2-68z+80 is positive: it has value 784 at
z=16 and positive derivative thereafter. Thus C_L has rank four in all
three block sizes. Consequently the actual homogeneous nu3 matrix has
rank 3b and the residual space has dimension d=b-4.

This statement is uniform in the global first dimension: L is not the
local half-width of the small block. Each block is embedded in a global
actual pure-tail construction with the same global powers.

The matrix identities themselves are valid for L>=4. An actual tensor
embedding additionally requires the reduction's s>=4, hence L=s+1>=5,
and enough global first coordinates: a must be at least the block size,
or the sum of all block sizes in an assembly. In particular the L=4
nine-slice check below is an abstract receiver check, not an embedding
of nine first slices into the a=7 tensor format.

## 3. Every sufficiently high monomial is onto the residual space

Let W=ker X, of dimension u+1, and consider

    M_n:W->V_L,  alpha |-> pi D^n alpha.              (4)

For every integer n>=max(4,L+2), M_n is onto. For u=4 it is an
isomorphism.

To prove this, define

    f_1(e)=(2^e-1)(2^e-2)/2,
    f_2(e)=(2^e-1)(2^e-4)/4.

For row j of X,

    (XD^e v)_j=2^e f_1(e) (2^(2e-1))^j,
    (XD^e w)_j=2^e f_2(e) (2^(2e-2))^j.             (5)

Therefore XD^(-n)C_L is a u-by-4 Vandermonde matrix with nonzero
column factors. Its four bases, after removing the common factor
2^(-2n), are

    2^(-1), 2^(2L-1), 2^4, 2^2.                    (6)

They are distinct. The corresponding exponents in the factors f are
-n,L-n,3-n,2-n, all avoiding their zeros in the stated range. Hence
XD^(-n)C_L has rank u. Since C_L is injective,

    dim ker(M_n)=dim(im C_L intersect D^n W)=4-u,
    rank(M_n)=(u+1)-(4-u)=2u-3=d.                   (7)

This proves the surjectivity without an estimate over finitely many n.

For the five-slice block, (4) is onto also for n=0 and n=1. At n=0
the two nonzero columns in (5) are those for D^L v and D^3w; at n=1
there are three nonzero columns. In either case two distinct bases give
row rank two, so (7) still gives rank one. This proves the isolated
special-source assertion in Section 6 of the companion reduction note.

## 4. The local simultaneous-column theorem

Take any at most d distinct cells (i,n), with n>=max(4,L+2), and assume
the exponents attached to cells sharing a first index i are distinct.
Assign one freely chosen alpha_i in W to each distinct first index.
Then the vectors

    pi D^n alpha_i                                  (8)

can be made linearly independent. Exponents belonging to different first
indices may coincide. Thus the assertion includes repeated first indices;
it is stronger than the individual surjectivity in Section 3.

All support indices in the following proof are one-based.

### Five slices

Here d=1, and Section 3 proves the assertion.

### Seven slices

For three cells sharing one first index, choose alpha supported on nodes
2,3,4 with entries (-1,1,-1). This lies in W. The determinant of C_L on
the complementary nodes 1,5,6,7 is

    56 z(z-1)(1425z^5-8898z^4
                 +14336z^3+14336z^2+14336z+14336).    (9)

It is positive for z>=16, since the first two terms group as
z^4(1425z-8898)>0 and the remaining terms are positive. Thus pi is
injective on the three chosen coordinate directions. The three vectors
in (8) are independent by the generalized Vandermonde determinant on the
three distinct positive nodes.

For a repeated pair, use alpha supported on nodes 1,2 with entries
(1,-1). The two corresponding quotient coordinate directions are
independent: the complement has a nonzero four-row C_L minor on nodes
3,4,5,6, namely

    -1344 z^3(z-1)(7z^2-68z+80).                    (10)

Any singleton column can then be chosen outside their span by Section 3.
If all first indices are distinct, use Section 3 successively. These are
all partitions of three, and also cover fewer columns.

### Nine slices: one repeated group and singleton groups

The vector

    alpha_odd=(1,0,-1,0,1,0,-1,0,1)

belongs to W. The four even rows of C_L have determinant

    -292950 z^2(z-1)(z+1)(z^2-32)(z^2-8),           (11)

nonzero for z>=16. Thus pi is injective on the five odd coordinate
directions. For any at most five distinct exponents, the vectors
pi D^n alpha_odd are independent by the generalized Vandermonde
determinant on nodes 2,8,32,128,512. Singleton groups can then be assigned
arbitrary images using Section 3. This covers the patterns 5,4+1,3+1+1,
2+1+1+1, and 1+1+1+1+1.

### Nine slices: the pattern 3+2

For the triple use alpha supported on nodes 6,7,8 with values (-1,1,-1).
For the pair use beta supported on nodes 1,2 with values (1,-1).
Both vectors lie in W. The quotient map is injective on the union of
these five coordinate directions because C_L on the complement
3,4,5,9 has determinant

    224 z^3(z-1)(7z^5+7z^4+7z^3+7z^2-15756z+30000). (12)

For z>=16 this is positive: already 7z^5>15756z, and every remaining
term in that grouping is positive. Each group spans its coordinate
subspace by its own Vandermonde determinant, and the two supports are
disjoint. Thus all five columns are independent even if exponents
coincide between the two groups.

### Nine slices: the pattern 2+2+1

For the pairs use vectors supported on nodes 1,2 with entries (1,-1),
and on nodes 8,9 with entries (-1,1). Their four quotient coordinate
directions are independent by the complementary minor (10) on nodes
3,4,5,6. Each pair is independent at distinct exponents. The singleton
then supplies a fifth independent vector by Section 3.

These cases exhaust all partitions of five. Subsets give the statement
for fewer than five cells. This completes the simultaneous-column proof.

The generalized Vandermonde assertion used here is elementary: a nonzero
linear combination of r distinct real powers has at most r-1 positive
zeros, by induction after division by the smallest power and Rolle's
theorem. Therefore evaluation at r distinct positive nodes is nonsingular.

## 5. A perfect four-slice block with the same two mixed long lines

Use any four distinct positive nodes. Take one star/star mixed point with
first row (1,1,1,1), and two E/E points with first rows (1,1,0,0) and
(0,0,1,1). The first row is the sum of the latter two, so the common
first reserve has dimension two.

The two E rows and their D or D^2 translates form invertible two-by-two
blocks. Thus the homogeneous equations force p_1=q_1=0. The radial
relation then gives p_0=D^3q_0. The four star equations form the
generalized Vandermonde matrix with exponents 0,2,3,4, which is
invertible. Hence all twelve homogeneous variables vanish. This block
has four slices, three mixed points, and surplus zero.

This proof works with the nonzero E tails; the E variables vanish as a
consequence of their actual mixed equations, not by deleting them.

## 6. Uniform block assembly and its arithmetic range

Use blocks with (slices,surplus) equal to

    (5,1), (7,3), (9,5), (4,0).

Their common first-reserve dimensions are respectively 3,4,5,2, each
at least its surplus. A direct sum therefore has a common first reserve
of dimension at least its total surplus, and an injective actual
homogeneous map.

Suppose a,gamma are positive integers, a-gamma is divisible by four,
and

    gamma <= (5a-20)/9.                              (13)

Set B=(a-gamma)/4. Choosing the block sizes amounts to writing gamma
as a sum of B entries from {0,1,3,5}. Condition (13) says
5B-gamma>=5. The representation follows explicitly:

* If gamma<=B, take gamma entries equal to one and the rest zero.
* If gamma>B and gamma has the same parity as B, use B odd entries,
  start with all ones, and distribute (gamma-B)/2 increments of size
  two, at most two increments per entry.
* If gamma>B and the parities differ, take one zero and use B-1 odd
  entries. The upper bound gamma<=5(B-1) follows from 5B-gamma>=5;
  the same increment construction applies.

Every block uses the same two mixed long lines. The total mark count is
(3a+gamma)/4, exactly as required for nu3. This is a uniform homogeneous
construction in a linear surplus range, not an extrapolation from a
nine-slice finite rank sample.

## 7. Simultaneous monomial inputs under hierarchical scaling

Fix a finite set of at most gamma cells (i,d), and distinct integer labels
n_d>=max(4,L+2) for distinct d. Choose M larger than
max n_d-min n_d. Scale the nodes in block g by a positive parameter R_g
and the block component of alpha_i by R_g^(Mi). Scaling leaves each
block's quotient subspace im C_L unchanged, since each of its four
generators is multiplied by a nonzero scalar. The input column has
block weight

    Mi+n_d,

and these weights are pairwise distinct for distinct cells.

Choose at most each block's residual capacity, with total equal to the
number of cells. In the determinant, order the R_g lexicographically.
The largest exponent of the first scale selects the unique set of
largest weights assigned to that block; repeat for subsequent blocks.
Its leading coefficient is a product of the nonzero local minors of
Section 4. Each block's alpha variables are independent. Consequently
the determinant polynomial is nonzero.

Independence of the chosen first covectors is another nonempty open in
the same product of common-reserve spaces, because the total reserve
dimension is at least gamma. It can be imposed together with the
detector minor. Positive distinct nodes and distinct squares can also
be imposed: a nonzero real polynomial cannot vanish on a positive
open box. Thus the scalar-input receiver is compatible with actual
common first covectors and actual head factors.

## 8. Exact scope and unresolved input problem

Sections 1--7 prove a uniform homogeneous receiver with surplus up to
(5a-20)/9 and a uniform simultaneous-column theorem for monomial radial
inputs D^n alpha. The input exponent n here is the exponent of g(F),
not that of q_star in the old zero-tail formula; the two differ by three.

An actual reserved tensor yields such an input only when its exact
radial response is known to be that monomial. The inherited safe range
is b+l<=s, with exponent n=s+b+l-1 and positive coefficient. It supports
only s-3 consecutive projection labels. Beyond that range the exact
response is the interpolation remainder in equation (5) of the
companion note. It can mix degrees and can depend on all global nodes.

Accordingly this note makes **no full gamma-plane nu3 detector claim**
beyond the proved old projection range, and no new opposite-parity
critical-width bound follows solely from it. The high-projection
reserved ideals and the reserved rows accompanying special stripes
remain the explicit input problem. The new receiver removes the
previous homogeneous bottleneck and supplies an exact uniform target
for solving that problem.

## Exact reproducibility

`verify_geometric_receivers.py` reconstructs (1)--(12) with rational and
symbolic arithmetic, checks the polynomial identities and the stated
support vectors, and records exact finite controls for every local
multiplicity pattern. These controls supplement the symbolic arguments
above; they are not the source of the assertions for all L and n.

<!-- END ROUND4 COMPONENT: nu3/GEOMETRIC_PAIRED_SCALAR_RECEIVERS.md -->

<!-- BEGIN ROUND4 COMPONENT: mixed/ATTAINABLE_KERNEL_JETS.md -->
# Attainable kernels, receiver jets, and actual shared-factor completion

2026-12-08 JST. Paper mathematics with exact finite-field controls. This
continues the frozen actual mixed-arm route. It proves reusable transfer
criteria and two symbolic families of actual shared-factor witnesses. It
does **not** close an unresolved Friedland format, and makes no historical
novelty claim. The unresolved issue is simultaneous receiver separation for
several active groups at the arbitrary odd critical budget.

## 1. Fixed notation and the limitation of the previous universal test

Let the first space be a direct sum of groups A_G. The actual parameter
space X consists of the prescribed own first vectors and the **same**
long-factor records (y_i,z_i) for all groups. For each G, write

    C_G(x): E_G -> F_G,       W_G(x)=ker C_G(x).

Here E_G=A_G^* tensor B^* tensor C^*, and C_G includes the first-only
equations at every mark and the two own long-arm equations at each own
mark. At a mixed mark with long pair (y_*,z_*), its actual contraction is

    M_G(x,h_G) F = (F(h_G,-,z_*), F(h_G,y_*,-))

in H=(B/<y_*>)^* direct-sum (C/<z_*>)^*. We work on a long-factor chart
where H is fixed. The common radial value is zero on W_G, so these are the
original mixed arms, not freely chosen receiver matrices.

The frozen universal-pair theorem tested every subspace of dimension at
most d inside the entire special W_G(x_0). This is sufficient, but it can
fail because of directions which no nearby generic kernel approaches.
The following distinction is also essential: an inactive group has
generic kernel dimension zero, while its special kernel may be nonzero.
No condition on its entire special kernel should be silently imposed.

## 2. A single attainable kernel is enough for an existence proof

Let U be a nonempty open subset of X on which every C_G has its generic
rank, and put d_G=dim W_G on U. Let

    Gamma = closure{(x,(W_G(x))_G): x in U}

inside X times product_G Gr(d_G,E_G). This is the graph closure for the
**actual common-factor family**. It is irreducible when X is irreducible.
A tuple (K_G)_G in the fiber Gamma_(x_0) is an attainable limiting tuple.
For d_G=0 its Grassmannian is a point and K_G=0, even if W_G(x_0) jumps.

**Theorem 1 (one attainable tuple).** Suppose (x_0,(K_G)) belongs to Gamma
and there is a tuple of actual mixed first components h_G for which

    direct-sum_G K_G -> H,       (v_G) -> sum_G M_G(x_0,h_G)v_G

is injective. Then an actual tuple in U admits an injective joint mixed
map. In particular a nonzero original tangent determinant exists whenever
the local constraints and this mixed map account for the complete tangent
system.

**Proof.** On the product Grassmannian the K_G are fibers of the
tautological bundles. The restricted joint map is regular, and full column
rank is open. Its full-rank open in Gamma contains the assumed point and
therefore intersects the dense graph over U. At that intersection the
tautological subspaces are the original W_G(x). The mixed components can
be held fixed at the specified h_G. QED.

One attainable tuple suffices. Requiring that **every** attainable tuple
over x_0 work is a stronger condition useful for an open neighborhood of
x_0; requiring every abstract d_G-plane in W_G(x_0) is stronger still.
For existence, neither stronger universal quantifier is necessary.
It is not legitimate, however, to select an arbitrary favorable plane in
W_G(x_0) and call it attainable. Attainability needs its own proof.

### Actual arcs supply the attainability proof

Let R=C[[tau]], K=C((tau)), and let x(tau) be an actual factor arc whose
generic point lies in U. For every group define the saturated kernel

    L_G = ker(C_G(tau): E_G tensor R -> F_G tensor R).

The quotient (E_G tensor R)/L_G embeds into F_G tensor R and is torsion
free. Over the discrete valuation ring R, L_G is therefore a direct
summand and is free of rank d_G. Reduction modulo tau gives a d_G-plane
K_G contained in ker C_G(0). This tuple belongs to Gamma_(x(0)), since
L_G is the extension of the generic kernel to the Grassmannian. These
are saturated kernels; substituting tau=0 into C and taking its entire
kernel is generally wrong.

## 3. Effective first obstructions and finite jets

Write C(tau)=C_0+tau C_1+... and choose any quotient map
pi:F -> F/im C_0. Put

    K^(1) = {v in ker C_0 : pi C_1 v=0}.                 (1)

**Proposition 2 (first obstruction).** Every attainable limiting kernel
along this arc is contained in K^(1). If dim K^(1) equals the generic
kernel dimension, equality holds. Consequently, injectivity of the
actual special mixed map on the direct sum of the active K_G^(1),
together with generic vanishing of inactive kernels along the arc,
implies an actual shared-factor witness.

**Proof.** For a lift v(tau)=v_0+tau v_1+... in L, the first two
coefficients of C(tau)v(tau)=0 are

    C_0 v_0=0,          C_0 v_1+C_1 v_0=0.

Taking the second equation modulo im C_0 proves (1). The limiting kernel
has its generic dimension, so equal dimensions imply equality. Apply
Theorem 1 to these actual limiting subspaces, including K_G=0 for every
inactive group. QED.

The matrix pi C_1 is not freely chosen. Both C_0 and C_1 are computed by
differentiating the same actual rank-one factors. Replacing it by an
independent matrix would lose the asserted application.

For an effective raw test choose a matrix L_0 with ker L_0=im C_0 and use

    C_flat = vertical_stack(C_0, L_0 C_1).

Then ker C_flat=K^(1). The previous raw J_d construction can be used with
this actual C_flat and with actual maps from the other limiting groups.
This tests the jet-restricted source, rather than all of ker C_0. As
before, common entries must be repeated literally. The pair coefficient
criterion is not altered; only the correctly justified source changes.

### Higher obstructions

Higher coefficients can be obtained by eliminating a constant full-rank
minor of C_0, dividing the resulting Schur complement by tau, and
repeating. These operations use invertible matrices over R and division
only of rows divisible by tau. They recover the saturated kernel L.
Equivalently, a candidate leading coefficient must admit compatible lifts
through all equations

    sum_(i=0)^j C_i v_(j-i)=0.

Checking one finite truncation is only a necessary condition unless its
resulting candidate space already has the known generic dimension, or
unless a full-rank certificate for the desired augmented matrix is
obtained. This avoids an unjustified passage from finite jets to a formal
solution.

## 4. Receiver jets are sometimes necessary even after saturation

Let B_G(tau) be an R-basis of L_G. Thus its columns give genuine
saturated kernel vectors and its reduction has rank d_G. Choose the
actual mixed first components, possibly regularly depending on tau. Let

    A(tau) = [ M_G(tau) B_G(tau) ]_G.

**Theorem 3 (weighted receiver criterion).** Suppose there is a matrix
Q(tau) over K, invertible over K, for which Q(tau)A(tau) is regular at
tau=0 and has full column rank there. Then the actual joint mixed map is
injective over K and an actual complex factor point with this property
exists. For polynomial or rational factor arcs, such a point is obtained
at some actual nonzero value of tau. A useful special case is
Q=diag(tau^(-w_j)) for nonnegative integer row weights w_j.

**Proof.** A nonzero full minor at zero is a nonzero power series, hence
the regularized matrix has full column rank over K. Multiplication by Q
does not change rank over K. Injection on the kernels over K implies full
column rank of the original block matrix consisting of all C_G equations
and the actual joint mixed rows. Some regular maximal minor on the actual
factor chart therefore has a nonzero formal pullback, so it is not the
zero regular function and is nonzero at an actual complex factor point.
For polynomial or rational factor arcs, the pulled-back original block
matrix has a nonzero rational minor in tau.
Clearing its denominators produces a nonzero polynomial and a nonempty
open of actual nonzero parameter values. This argument also works when
the chosen saturated bases have formal power-series coefficients. For a
general nonconvergent formal factor arc no numerical evaluation of the
arc is asserted. QED.

This theorem does not require the ordinary special map to inject the
limiting kernel. A direction may first become visible at order tau, and
a receiver row divided by tau records that first nonzero observation.
The permitted division is an algebraic rank argument for tau != 0; it
does not assert that a divided row was an original tangent at tau=0.

For several active groups, it suffices that their regularized limiting
images are individually injective and lie in disjoint specified receiver
subspaces. More generally, the **joint** limiting matrix must be full
rank. Separate injections and a dimension inequality do not prove this.
The same Q must be applied to the actual common receiver, and every
B_G must arise from the same common factor arc. This is the remaining
relative-position obligation in a general odd-format application.

### The coefficient test can be applied after actual jet regularization

For one active pair group choose its saturated basis B_P(tau), of rank d,
and saturated bases for all other active groups. Suppose a single Q(tau)
regularizes both actual pair coefficient maps and the other joint map:

    P_i^eff = [Q(tau) M_i(tau) B_P(tau)]_(tau=0),
    R^eff   = [Q(tau) M_other(tau) B_other(tau)]_(tau=0).

The existing coefficient test applied to P_0^eff+lambda P_1^eff modulo
im R^eff is sufficient: R^eff must be injective and its actual raw
coefficient block of degree d-1 must be injective. The frozen universal
pair theorem then supplies a lambda for which the **joint** regularized
limit is injective, and Theorem 3 returns to the original actual family.
The receiver and source dimensions retain their original budget
d+dim(other active kernels)<=dim H. The effective coefficients are
derived from the single actual arc; they cannot be chosen independently.

## 5. Finite-jet completion makes inactive groups vanish

**Lemma 4 (higher-tail completion).** Let x^0(tau) be a polynomial arc in
an affine actual-factor chart. Suppose a selected actual active augmented
matrix has a square full-column minor

    Delta(x^0(tau)) = c tau^v + higher powers,       c != 0.

Suppose each inactive group's zero-kernel locus is a nonempty open of the
same factor chart. Allow independent coefficient vectors a in every
factor coordinate needed to meet these opens, and set

    x(tau,a)=x^0(tau)+tau^N a,             N>v.

If the evaluation map a -> x(1,a) is dominant onto X, some choice of a
makes all inactive kernels zero generically along the arc, while Delta
retains its coefficient c tau^v. More generally it suffices that the
inverse image of each inactive zero-kernel open is nonempty.

**Proof.** Polynomial evaluation gives
Delta(x(tau,a))-Delta(x^0(tau)) divisible by tau^N. Thus the nonzero leading
coefficient is preserved for every a. A defining nonzero maximal minor
for each inactive zero-kernel open pulls back at tau=1 to a nonzero
polynomial in a by dominance, or by the stated weaker hypothesis. Their
product is nonzero because the affine coefficient space is irreducible.
Choose a off its
zero set. Each inactive minor is then a nonzero polynomial in tau, so all
inactive kernels vanish over C(tau). The leading active minor is still
nonzero. QED.

For merely retaining nonvanishing, as opposed to retaining a particular
leading coefficient, an arbitrary higher-tail order also works whenever
the active nonvanishing polynomial is nonzero at a=0 and the relevant
inactive polynomials pull back nontrivially. The stronger N>v version is
convenient because it keeps the certified active jet unchanged.

This is precisely where special inactive kernels may jump and disappear.
Their special dimension is not charged to the receiver budget. The
lemma does require actual generic vanishing of each inactive group; it
cannot be applied to an active group by calling it inactive.

## 6. An infinite actual family detected by first source jets

Let m>=4 be even, t=m-2, p=m-1, q=m, and take A_1=A_2=C^2. The common
long spaces are B=C=C^m. In A_1 choose t own points

    x_i=(1,lambda_i),       y_i=z_i=e_i,       1<=i<=t,

where all lambda_i are distinct and nonzero. Put
w_i=(-lambda_i,1), a fixed generator of the annihilator of x_i. Let the
mixed point have long pair (e_p,e_q) and A_1 component h=(1,0).

Assign all the following outside points to A_2:

* three core pairs (e_p,e_p), (e_q,e_p), (e_q,e_q);
* for j=1,...,t/2, pairs (e_q,e_(2j-1)+tau e_(2j));
* for j=1,...,t/2, pairs (e_(2j-1)+tau e_(2j),e_p).

There are m+1 A_2 own marks and one mixed mark, hence r=2m. Own A_2 first
vectors may be arbitrary initially. The pair A_1's exact generic local
dimension is d=2m-4: with E=m+2 first-only outside marks, the frozen exact
pair formula gives 2m^2-2mt-2E=2m-4.

The A_1 own constraints make the marked t by t square zero. Each
remaining strip cell has direction w_i, and the unmarked 2 by 2 core has
two free first components per cell. The mixed first-only mark and the
three core marks kill that whole core. Write a_i for the row-q strip and
b_i for the column-p strip. Each row probe imposes

    a_(2j-1) w_(2j-1) + tau a_(2j) w_(2j)=0,

and each column probe imposes the analogous equation for b. Since the
two w's are independent, both scalar coefficients vanish for tau!=0.
The first obstruction at zero already kills the second coefficient:
a first-order change of the first coefficient lies along w_(2j-1) and
cannot cancel a nonzero multiple of w_(2j).

The saturated limiting kernel therefore consists exactly of the 2t
visible strip cells

    (i,q) and (p,i),       1<=i<=t,

one line w_i at each. Its mixed map at h=(1,0) is diagonal with nonzero
entries -lambda_i, each twice. Thus Proposition 2 applies, and its mixed
determinant is, up to sign, product_i lambda_i^2.

At tau=0 the actual A_1 special kernel has dimension 3t. Its t extra
strip directions lie off the mixed star and are killed by **every**
mixed A_1 component. The old special J_d therefore fails for every d>=1.
This is an actual rank-one factor family, not an abstract pencil example.

A_2 has m+1 own marks. The generic conormal for m full pair tangents is
zero: choose m distinct slopes and long pairs (e_i,e_i); all marked
diagonal and off-diagonal cells vanish. The extra point cannot undo this.
Consequently its zero-kernel locus is nonempty open. Add sufficiently
high-order free tails to these same A_2 factor records and apply Lemma 4.
The active first source jets are unchanged, while the A_2 generic kernel
is zero. The original joint map is thereby injective on actual shared
factors. For m>=6 the special A_2 kernel is nonzero: cells between two
different even indices have no own incident row or column and were not
sampled by a first-only mark. This explicitly realizes an inactive jump.

This family is one point above the A=4 critical count. Its purpose is to
validate the stronger attainable-kernel transfer in a symbolic family;
it is not new Friedland coverage.

## 7. A tight-count actual family requiring receiver jets

Keep m,t,p,q, the A_1 own points, and the mixed mark as above. Put h=t/2.
Now assign the following m outside marks to A_2:

1. the core pair (e_q,e_p);
2. the row pair (e_q,e_q+tau e_1), followed by
   (e_q,e_3+tau e_4), ..., (e_q,e_(t-1)+tau e_t);
3. the column pair (e_p+tau e_2,e_p), followed by
   (e_3+tau e_4,e_p), ..., (e_(t-1)+tau e_t,e_p);
4. the cross pair (e_q+tau e_1,e_2+tau e_p).

Empty lists in the middle are omitted at m=4. The count is
1+h+h+1=t+2=m. Including t own A_1 marks and the mixed mark gives

    r=2m-1=ceil(4m^2/(2m+2)).

The expected local dimensions are (d_1,d_2)=(2m-2,0). Indeed A_2 has m
own marks, and the exact pair formula gives
2m^2-2mt-2(m+1)=2m-2 for A_1. All pairs at tau=0 are coordinate pairs.

### Literal A_1 kernel computation

Let u_i and v_i be the scalar visible strip coefficients at (i,q) and
(p,i); let a_i and b_i be the off-star coefficients at (q,i) and (i,p).
Write U=F(p,p), V=F(q,p), W=F(q,q), each in A_1^*. The mixed first-only
equation is F(p,q)=0. The outside equations are exactly

    V=0,
    W+tau a_1 w_1=0,
    a_(2j-1) w_(2j-1)+tau a_(2j) w_(2j)=0   (2<=j<=h),
    U+tau b_2 w_2=0,
    b_(2j-1) w_(2j-1)+tau b_(2j) w_(2j)=0   (2<=j<=h),
    a_2 w_2+tau V+tau^2 b_1 w_1=0.

The marked-square term in the cross equation is zero. For tau!=0 these
equations kill a_2,b_1 and all a_i,b_i with i>=3. They leave precisely

    (u_i,v_i)_(i=1)^t, a_1, b_2,
    W=-tau a_1 w_1,       U=-tau b_2 w_2.              (2)

These 2t+2=2m-2 columns form an R-basis of the saturated active kernel.
Their reductions are independent. At h=(1,0), the mixed map on (2) is
diagonal after ordering receiver coordinates: the visible entries are
-lambda_i twice, while the two core-star coordinates are
tau lambda_1 a_1 and tau lambda_2 b_2. Hence

    det M|L = +/- tau^2 lambda_1 lambda_2
                        product_(i=1)^t lambda_i^2.   (3)

This is a genuine actual mixed determinant. The mixed receiver has exactly
d_1=2m-2 dimensions, so its source and target budgets are tight.

At tau=0, the special active kernel instead has dimension 3m-5. It has
m-1 off-star directions killed by every first component. The old J_d
cannot be injective there. The attainable limiting d_1-plane itself
contains the invisible directions a_1 and b_2, so Theorem 1 with the
ordinary special receiver also fails. Dividing exactly the two core-star
receiver rows by tau makes (3) a nonzero constant. Thus Theorem 3 applies
with two receiver weights equal to 1 and all other weights zero.

Here the first source obstruction alone has dimension d_1+1: the cross
probe's remaining b_1 coefficient first appears at order tau^2. The second
source obstruction removes b_1 and gives exactly the saturated limiting
d_1-plane. Even this correctly saturated plane has the two ordinary
receiver-kernel directions just described. Thus the source's second jet
and the receiver's first jet perform distinct jobs.

### Original augmented minor and the shared inactive group

One can see nonvanishing without a kernel basis as follows. Impose the
own tangents and the full mixed A_1 tangent first. Its corank is 2m: after
relabeling the marked column of the mixed point, it is the ordinary pair
normal form with m-1 marked positions. The outside core point removes two
coordinates. Each of the h row probes and h column probes removes two
strip coordinates with determinant tau times a nonzero difference of
slopes; this includes a mixed slope zero paired with lambda_1 or lambda_2.
The final cross removes the two leftovers with determinant tau^2 times
a nonzero difference of slopes. Therefore a selected full active
augmented minor has order

    2h+2=m

in tau and nonzero leading coefficient. All these rows are original
actual constraints. Taking free tails of order tau^(m+1) in A_2's own
factor records preserves this coefficient exactly. At tau=1 those tails
can realize any m own A_2 points, including its explicit zero-conormal
witness. Lemma 4 makes A_2 inactive generically on the same arc, and the
full original A=4 tangent family spans at its critical count.

This is not new coverage: the A=4 case was already closed. What is new in
this continuation is the explicit common-factor degeneration, the actual
determinant (3), and the demonstration that source saturation alone can
miss detection appearing in the receiver's first jet. No independent
generic receiver plane or accepted status for PR169348 is used.

## 8. Exact controls and the outstanding odd-format obligation

`verify_attainable_jets.py` constructs literal original pair conormal
matrices and mixed contractions. It checks the expected local ranks,
the special common-kernel obstructions, the first-obstruction space for
the first family, the tight family's second source obstruction, its
saturated basis and receiver-jet matrix, the valuations of selected
original augmented minors, and actual shared-factor perturbations with the second
pair inactive. It also records an explicit negative control: in the
tight family the ordinary receiver kills two saturated limiting vectors,
so the claim that saturation by itself suffices is rejected.

The useful general package is now:

* restrict special sources to proved attainable limits;
* if necessary retain the first nonzero receiver observations;
* complete inactive groups by higher-order tails on the same factors;
* prove the **joint** regularized receiver minor for all active groups.

The last item remains open at arbitrary smaller odd widths. The two
families above have a single active pair; their success does not prove
that several active groups can use the same receiver coordinates without
collision. A general odd-family application must construct the common
arc, the actual saturated kernels, and a nonzero joint leading minor
within its original rank budget. Dimension counts alone do not do this.

## Dependencies and provenance

Frozen local dependencies, read without modification:

* `round3/mixed/UNIVERSAL_PAIR_TRANSFER.md`: universal coefficient test,
  raw J_d, and corrected active-only coordinate obstruction.
* `round3/mixed/sources/ACTUAL_MIXED_RELATIVE_POSITION.md`: original actual
  shared-factor contraction and joint nonvanishing obligation.
* `round3/mixed/sources/EXACT_PAIR_RECTANGULAR.md`: exact local pair
  dimension, and its literal strip-pairing construction.
* `round3/mixed/sources/QUADRUPLE_SATELLITE_PROOF.md`: local quadruple
  range and the remaining joint mixed-arm limitation; no new quadruple
  theorem is assumed here.

The arguments above are derived here. The two actual families reuse the
frozen local strip-pairing mechanism in a controlled common-factor arc.
No archive-wide novelty claim, new literature theorem, Lean verification,
official submission, or closure of the assigned odd parent is asserted.
<!-- END ROUND4 COMPONENT: mixed/ATTAINABLE_KERNEL_JETS.md -->

<!-- BEGIN ROUND4 COMPONENT: root/JET_MULTIGRADED_COMPOSITION.md -->
# Exact multigraded criterion after actual source saturation and receiver jets

2026-12-08 JST. This addendum incorporates a concurrent research-ledger
entry discovered during the final save. It is a proved composition
criterion, not a general actual nonvanishing construction or new range
of Friedland formats. No new Lean verification is claimed.

## 1. Comparison with the concurrent result

The concurrent `multigraded-mixed-detector` note proves an exact universal
criterion for quotas d_g inside possibly larger special kernels W_g.
Its multigraded polynomial-kernel condition includes a restriction that
the coefficient span in each W_g have dimension at most d_g. Omitting
that restriction gives a sufficient linear test, which can be strictly
stronger. The saved `MULTIGRADED_STRICTNESS.md` gives an explicit example:
two groups, d_1=d_2=1, W_1=W_2=C^2, and

\[
M_1(x_1)v_1=x_1\otimes v_1,\qquad
M_2(x_2)v_2=v_2\otimes x_2.
\]

Every prescribed pair of source lines is detectable, but
\((v_1,v_2)=(x_2,-x_1)\) is a nonzero polynomial relation. Its two
coefficient spans have dimension two, exceeding the quotas. This does
not contradict the exact rank-constrained criterion.

Our saturated-kernel construction naturally supplies sources of exactly
their generic dimensions. On those sources the coefficient-span
restriction is automatic. This gives the following exact linear test
for the chosen effective limiting map.

## 2. Actual setup and parameter independence

Let the actual common-factor arc be \(\mu(\tau)\), with saturated
active kernels \(\mathcal L_g\) of rank \(d_g\ge1\) over
\(R=\mathbb C[[\tau]]\). Fix an R-basis matrix \(B_g(\tau)\) for
each kernel. Inactive generic-zero groups have no source in this active
test. Generic vanishing on the entire parameter space does not imply
vanishing on a particular arc; the return to the full system below
requires vanishing along the chosen or completed arc.

Let \(X_g\) be the permitted mixed-first-parameter space of dimension
\(l_g\ge1\). These parameter spaces vary independently; all long
factors and all other actual factors still come from the same arc.
The actual map \(M_g(\tau,x_g)\) is homogeneous linear in \(x_g\).
For several mixed marks, their first components and receiver spaces
are concatenated in the original way.

Assume ONE Laurent matrix \(Q(\tau)\), invertible over
\(K=\mathbb C((\tau))\), has been chosen on the common receiver H.
It is independent of every \(x_g\). Assume it regularizes each
coefficient of every map
\(Q(\tau)M_g(\tau,x_g)B_g(\tau)\). Define

\[
A_g(x_g)=
\left.Q(\tau)M_g(\tau,x_g)B_g(\tau)\right|_{\tau=0}:
\mathbb C^{d_g}\longrightarrow H. \tag{1}
\]

These are linear families with linked actual coefficients. Parameter
independence of Q is needed for the stated multidegrees; a normalization
depending rationally on x_g is not covered by this formulation. Likewise
the B_g must come from the same arc and be independent of the mixed-first
parameters. In the actual conormal setup, those parameters do not enter
the first-only constraints or the own pure-arm constraints defining C_g.

## 3. Exact coefficient criterion at the effective limit

Let \(P_e\) be the multihomogeneous polynomials on \(\prod_gX_g\)
of multidegree \(e\). Put \(D=(d_g)_g\), and let \(1_g\) denote
the g-th unit vector. Form the finite linear map

\[
\mathcal T_D:
\bigoplus_g\left(\mathbb C^{d_g}\otimes P_{D-1_g}\right)
\longrightarrow H\otimes P_D,
\qquad (v_g)\longmapsto\sum_g A_g(x_g)v_g(x). \tag{2}
\]

**Theorem.** The following statements are equivalent:

1. Some tuple \((x_g)_g\) makes the entire effective map
   \(\bigoplus_g\mathbb C^{d_g}\to H\) injective.
2. \(\mathcal T_D\) is injective.

**Proof.** If statement 1 holds, a full column minor of the combined
matrix A(x) is a nonzero polynomial. Hence A is injective over the
rational function field in all x variables. Every polynomial relation,
in particular one in the domain of (2), is zero. Thus statement 2 holds.

Conversely suppose statement 1 fails. Over the rational function field,
let r be the rank of A, strictly less than its number of columns. Choose
r independent columns and r rows with a nonzero r-square determinant,
and one additional column. Signed cofactors on these r+1 columns give
a nonzero polynomial relation. It is a relation on all rows, because
the rank is r over that field. For r=0, any one zero column gives the
constant relation directly.

Let a_g be the number of selected columns from group g. There are only
d_g columns in that group, so a_g<=d_g. The cofactor belonging to a
selected column from g has multidegree a-1_g: each matrix column is
linear in exactly its own group variables. Multiply every cofactor by
the same nonzero monomial of multidegree D-a. Such a monomial exists
because all degree coordinates are nonnegative and each l_g>=1. The
result is a nonzero relation in the domain of (2). This contradicts
statement 2. QED.

The exact source dimension is essential. If a source had dimension
n_g>d_g, the cofactor selection could have a_g>d_g and the needed
degree padding would fail. Equivalently, coefficient spans could exceed
the quotas, exactly as in the concurrent strictness example.

## 4. Return to actual shared factors and the original grid

If (2) is injective, choose the tuple in statement 1. The matrix
\([Q(\tau)M_g(\tau,x_g)B_g(\tau)]_g\) is then regular and has full
column rank at zero. The weighted receiver theorem in
`../mixed/ATTAINABLE_KERNEL_JETS.md` proves injectivity on the original
saturated kernels over K. Actual inactive completion may be performed
using that note's higher-tail lemma when its hypotheses are satisfied.

The active augmented matrix therefore has a nonzero full minor along
the actual arc. To conclude this for the FULL original block matrix,
assume that every inactive kernel already vanishes over K, or carry out
an actual higher-tail completion satisfying the cited lemma and
preserving the active minor. Under that additional condition, all local
constraints and mixed arms together have a nonzero full minor. For a general
formal arc this shows that the corresponding original regular minor is
not identically zero on the actual parameter space, so an actual complex
factor point exists. For a polynomial or rational arc, some nonzero
complex parameter value also works after excluding poles and minor zeros.

If these are the complete original conormal equations at the prescribed
critical point count, the tangent map is surjective. One nonzero original
tangent minor of degree at most 2am^2 gives the assigned fixed coordinate
grid by interpolation, just as before. No degree claim is made about the
larger coefficient determinant (2); it is only a certificate that some
original minor is nonzero.

The equivalence in Section 3 concerns the selected effective limiting
family (1). It is **not** an equivalence with existence of any original
Friedland witness: a poor choice of arc or receiver
regularization may give a bad effective limit even when another
construction would work. A change of genuine saturated R-bases is
invertible at zero and does not change injectivity of the effective map.

## 5. Dimension check and the remaining constructive task

Put

\[
N=\prod_g\binom{d_g+l_g-1}{l_g-1},\qquad h=\dim H.
\]

Then

\[
\dim\operatorname{dom}\mathcal T_D
=N\sum_g\frac{d_g^2}{d_g+l_g-1},
\qquad
\dim\operatorname{codom}\mathcal T_D=hN. \tag{3}
\]

Because l_g>=1, each fraction in (3) is at most d_g. Thus the original
receiver budget h>=sum_g d_g already implies the coefficient matrix has
enough rows. The extra-special-kernel budget in the concurrent note no
longer creates a separate dimension obstruction after source saturation.
This is a size check, not a proof that the coefficient matrix is full rank.

For an unresolved odd format one still has to construct the actual common
arc and a common Q which regularizes every active coefficient map, and
prove that (2) is injective. Its size can grow quickly with the group
count. The theorem provides an exact finite linear target at the effective
limit; it does not supply the missing actual joint determinant on its own.

## Provenance

The concurrent entry was read at research main
`78ea7ae01dfc4690a393895c56b19356291109b0`, ledger
`626b4107bcb8001b056ca8002a43c5549c2df6f9`. The entire preceding ledger
was preserved as an exact prefix. Exact retained comparison sources:

- `../concurrent/sources/MULTIGRADED_MIXED_DETECTOR.md`, Git blob
  `f50cd17382a204b1aab50804b64ed766a1884501`.
- `../concurrent/sources/MULTIGRADED_STRICTNESS.md`, Git blob
  `c02afa0f872ffc020708da4fc8926eaa55f15114`.

The mathematical cofactor argument is written in full above. The source
and receiver-jet hypotheses are the separately reviewed current note
`ATTAINABLE_KERNEL_JETS.md`, SHA-256
`caa816d6da70cde5f3c53a95a742c27020e85c334bf1d5845c1880a4fbb69d5e`.
The concurrent note's arithmetic-only Lean status is not promoted to a
geometric Lean verification here.
<!-- END ROUND4 COMPONENT: root/JET_MULTIGRADED_COMPOSITION.md -->

<!-- BEGIN ROUND4 COMPONENT: baseline/PROOF.md -->
# Integrated proof: square-root surplus and actual universal-pair transfer

2026-12-08 JST. The first four components are new in this continuation. The last component is the previous complete integrated proof, preserved verbatim as the mathematical baseline. Every component below is byte-for-byte identical to its separate file. No general solution or new Lean verification is claimed.

External progress and accepted-source comparison are in [external/EXTERNAL_PROGRESS_COMPARISON.md](external/EXTERNAL_PROGRESS_COMPARISON.md). Exact source provenance and reviews are in SOURCE_MANIFEST.json and REVIEW_LOCKS.json.

<!-- BEGIN COMPONENT: geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md -->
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
<!-- END COMPONENT: geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md -->

<!-- BEGIN COMPONENT: root/SQRT_TAIL_AND_BORDER_BANDS.md -->
# Exact critical tail from the square-root surplus extension

2026-12-08 JST. All span statements are over the complex numbers and use the
original three tangent arms. This is a written mathematical continuation;
the whole assigned parent has not been proved or verified in Lean.

## 1. Definitions and dependencies

Let
\[
a=2s+1\ge49,\quad \rho=s-1,\quad C=a(a-2)^2,\quad
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]
Write \(\operatorname{Spans}(a,m,r)\) when fixed factors
\(x_t\in\mathbb C^a,y_t,z_t\in\mathbb C^m\), \(1\le t\le r\), satisfy
\[
\sum_t\left(\mathbb C^a\otimes y_t\otimes z_t+
x_t\otimes\mathbb C^m\otimes z_t+
x_t\otimes y_t\otimes\mathbb C^m\right)
=\mathbb C^a\otimes\mathbb C^m\otimes\mathbb C^m. \tag{1}
\]
The factors are chosen before the tensor to be represented. Put
\[
T_\rho=\min\left(
\left\lfloor\frac{1+\sqrt{4\rho-3}}2\right\rfloor,
\left\lfloor\frac{\rho-14}3\right\rfloor\right),\qquad
G=\rho+T_\rho-((a+\rho+T_\rho)\bmod4). \tag{2}
\]

The new source [SQRT_SURPLUS_UNIVERSAL_DETECTORS.md](../geometry/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md)
proves full universal actual-head detection at every positive
\(\gamma\le G\) with \(a+\gamma\equiv0\pmod4\). It includes every lower
level. The frozen OPENNESS_TRANSFER.md transfers this to unrestricted
mixed factors, with the expected core dimension used below.

The inherited exact width-one border is EXACT_BORDERS.md, original Git blob
90486327b5579ad4a636ad67c55373fa6623e8bb. The previous both-parity result is
MAXIMAL_SURPLUS_TAIL_COROLLARY.md, SHA-256
5a05b62b4585bb728d43ea3e2e53a926a70176f0a14455073102a1aab5f8db61.
The old nu3 detector is EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md, original
Git blob 52fb2523512efc953fce06af485ef3be0426ccae. Exact copies and source
hashes are retained in this bundle. The finite checks below verify
arithmetic consequences of these written infinite-family proofs.

## 2. A complete tail for one parity

For an admissible positive \(g\), define
\[
Z(g)=as^2-\frac{a+g}{4}(a+2s-2),\qquad
M(g)=s+2\left\lceil\frac{Z(g)}g\right\rceil. \tag{3}
\]

**Theorem 1.** Every integer
\[
\boxed{m\ge M(G),\qquad m\equiv s\pmod2} \tag{4}
\]
satisfies \(\operatorname{Spans}(a,m,R_a(m))\), including the original
bounded integer factor requirement.

First,
\[
4Z(g)=C-g(2a-3). \tag{5}
\]
Thus \(M(g)\) is the least integer of parity \(s\) at least
\[
\Theta(g)=\frac{C}{2g}-\frac{a-2}{2}. \tag{6}
\]
For a width in (4), write \(m=s+2q\), \(r=R_a(m)\),
\(k=r-aq\), \(\gamma=4k-a\), \(D=a+2m-2\), and
\(\sigma=rD-am^2\). Direct expansion gives
\[
\gamma D=C+4\sigma,\qquad 0\le\sigma<D. \tag{7}
\]
Therefore \(\gamma\) is the smallest positive integer of residue
\(-a\pmod4\) that is at least \(C/D\). Since \(m\ge\Theta(G)\),
\(D\ge C/G\), so \(0<\gamma\le G\). In particular \(k=(a+\gamma)/4\)
is an actual nonnegative point count. Use the new detector at this
current critical remainder.

The expected core has conormal dimension \(Z(\gamma)\), since
\(k\le a\) and \(k-1\le(s-1)^2\). Unrestricted universal detection
and the original cross-head reconstruction leave conormal dimension
\([Z(\gamma)-q\gamma]_+\). The exact budget is
\[
q\gamma-Z(\gamma)=r(a+2m-2)-am^2=\sigma\ge0. \tag{8}
\]
Thus the conormal is zero. A carry changes the remainder and therefore
changes which proved detector is used; it does not retain a fixed \(k\)
past its interval and does not delete an excess point.

## 3. Size of the gain

For \(\rho\ge32\), the quadratic condition alone determines \(T_\rho\).
Indeed its maximum \(t\) is at least six. If \(t=6\), then
\(\rho\ge32>3t+13\); if \(t\ge7\), then
\(\rho\ge t(t-1)+1>3t+13\). Consequently
\[
T_\rho=\left\lfloor\frac{1+\sqrt{4\rho-3}}2\right\rfloor
=\sqrt\rho+O(1),\qquad
G=\frac a2+\sqrt{\frac a2}+O(1).
\]
Substitute in (6), with parity rounding less than two, to obtain
\[
\boxed{M(G)=a^2-\sqrt2\,a^{3/2}+O(a).} \tag{9}
\]
This is a one-parity threshold. An explicit real upper bound, for odd
\(a\ge67\), is
\[
M(G)<
\frac{a(a-2)^2}{a+\sqrt{2a-6}-11}-\frac{a-2}{2}+2. \tag{10}
\]
Indeed \(T_\rho>\sqrt\rho-1\), and residue rounding loses at most three,
so \(2G>a+\sqrt{2a-6}-11>0\).

The old maximal one-parity cap was \(G_{\rm old}=\rho+(s\bmod4)\).
Since \(T_\rho\ge3\), \(G\ge G_{\rm old}\), and
\(M(G)\le M(G_{\rm old})\). The first strict gain is at \(a=57\).

| a | old maximal cap | G | old one-parity threshold | new threshold | covered parity |
|---:|---:|---:|---:|---:|---|
|57|27|31|3166|2754|even|
|65|31|35|4130|3654|even|
|67|33|37|4257|3793|odd|
|101|51|55|9656|8950|even|
|129|63|71|16450|14590|even|
|201|99|107|40102|37096|even|
|501|251|263|248256|236918|even|
|1001|499|519|1000502|961928|even|

These are evaluations of the proved formulas, not isolated cases used
to infer a uniform theorem.

## 4. Additional widths of the opposite parity

**Theorem 2.** If
\[
m\ge M(G),\quad m\not\equiv s\pmod2,\quad
R_a(m)-R_a(m-1)=s+1, \tag{11}
\]
then \(\operatorname{Spans}(a,m,R_a(m))\).

Let \(u=m-1=s+2q\). Its parity gives \(u\ge M(G)\), and Theorem 1
gives span at \(r=R_a(u)=aq+k\). The geometric range gives \(G<3a/5\).
At the start and at every later source width,
\[
q\ge\frac{Z(G)}G>
\frac{5(a-2)^2}{12}-\frac{2a-3}{4}>s^2, \tag{12}
\]
where the last difference is \((a^2-10a+13)/6>0\).

The inherited exact width-one border with \(l=s+1\) added points
requires \(2r\ge(a-l)(2u-l+1)=s(2u-s)\). Its excess is
\[
2r-s(2u-s)=2q+2k-s^2>0. \tag{13}
\]
The finite actual-factor determinant opens for the old span and border
intersect on their common parameter space. The new span has
\(r+l=R_a(m)\) points by (11).

For the exact alternatives, put \(D_u=a+2u-2\). Equation (12) gives
\(D_u>a^2-2\), and
\[
\frac{a(u+1)^2}{D_u+2}-\frac{au^2}{D_u}
=\frac a2-\frac{C}{2D_u(D_u+2)}\in(s,s+1). \tag{14}
\]
(The inequality \(C<(a^2-2)a^2\) holds for every \(a\ge3\).)
Thus the critical increment is \(s\) or \(s+1\). Theorem 2 uses the
larger increment. It does not add \(s+1\) points when only \(s\) are
available at the target's critical rank.

Equivalently, let \(g=4(R_a(u)-aq)-a\), and use the core width \(s+1\)
to define \(g'=4(R_a(m)-aq)-3a\). Then
\(g'(a+2m-2)=C+4\sigma_m\), with
\(\sigma_m=R_a(m)(a+2m-2)-am^2\), and \(g'\equiv a\pmod4\).
In particular the same smallest-residue characterization applies. Also
\[
g'=g+2\ \Longleftrightarrow\
R_a(m)-R_a(u)=s+1;
\]
the other possibility is \(g'=g-2\).

A contiguous consequence is that, for any admissible \(2<g\le G\),
all integer widths
\[
\boxed{M(g)\le m<\Theta(g-2)} \tag{15}
\]
are covered. The parity-\(s\) widths follow from Theorem 1.
At an opposite-parity width, \(C/(a+2m-2)>g-2\), so its target
remainder is at least \(g+2\). Its source is at least \(M(g)\),
so its source remainder is at most \(g\). Equation (14) forces
source remainder \(g\), target remainder \(g+2\), and the larger
increment. Empty intervals cause no issue.

## 5. The retained both-parity theorem and the remaining gap

Let \(G_3\) be the largest positive integer at most \(s-3\) congruent
to \(a\pmod4\). The old nu3 detector applies whenever an opposite-parity
target's remainder is at most \(G_3\). The frozen argument with
\(G_*=G_3+2\) proves every integer width \(m\ge M(G_*)\), and in
particular every \(m\ge\lceil a^2+9a/2+64\rceil\). It remains valid.
Theorems 1 and 2 add widths below that retained threshold.

The smaller-increment case \(g'=g-2>G_3\) is not closed here.
Passing from core width \(s\) to \(s+1\) raises the free strip column
count from \(a\) to \(3a\); openness on the old fixed-width parameter
space does not control those extra \(2a\) columns. The separate
geometry note records the exact limitation of the old zero-E-tail
construction. No assertion of impossibility for other constructions
is made.

## 6. Reuse of an accepted common-parameter lemma

The accepted source from PR186099 is
[ACCEPTED_SQUARE_REDUCTION_PR186099.lean](../external/sources/ACCEPTED_SQUARE_REDUCTION_PR186099.lean).
Its lemmas ThreeEvenWitness.surjectivity_polynomial and
ThreeEvenWitness.simultaneous_surjectivity give a precise external
counterpart of our finite common-open steps.

At an actual surjective specialization \(M(\lambda_0)\), fix a right
inverse \(B\). Then \(\det(M(\lambda)B)\) is a polynomial with value
one at \(\lambda_0\); its nonvanishing implies surjectivity.
For finitely many actual matrix families on the same parameter space,
the product of their nonzero determinant polynomials is nonzero.
The conditions can therefore hold simultaneously over \(\mathbb C\).

This justifies compatibility of already established finite rank opens,
including (13), the covector/incidence choices, and finite head and
cross-head reconstruction conditions. It does not establish an individual
nonzero determinant before an actual witness or symbolic proof is supplied.
Universal detection of moving subspaces still requires the relative
Grassmannian argument. A finite product does not replace that argument.

The source blob is c4b325ec64071b66d4c9274bd0f28f57507c4220 at commit
16711f9120345d21a65dd6a58f48351f8805c90c in
lefttosolve2/open-math-agents. Acceptance and exact saved bytes are
recorded in the external source manifest. The present geometric proof
has not been translated into a Lean theorem.

## 7. Original bounded-factor quantifiers

Set \(N=am^2\). From a full-span configuration choose one nonzero
\(N\)-square minor of the original tangent matrix. Its entries are
products of two factor coordinates, so its total and individual degrees
are at most \(2N\). Repeated univariate interpolation shows that this
nonzero polynomial cannot vanish on every point of
\(\{0,1,\ldots,2N\}^v\), where \(v\) is the number of factor coordinates.
Some fixed factor tuple in that grid still makes the original matrix
surjective.

This step uses a single original tangent minor, not the product of
every auxiliary determinant, which might have a larger degree.
The result is exactly
\[
\exists x,y,z\in\operatorname{Fin}(2N+1)\quad
\forall T\quad\exists u,v,w
\]
with the original three-arm identity and exactly \(R_a(m)\) points.
No tensor-dependent factor choice is introduced. This agrees with the
parent source blob bc73a94c5ea4f7cc354ad490763be63b21276e26.

The whole parent for every admissible \(m\ge a\) remains open.
The exact new ranges, retained results, and unresolved obligations
are kept separate.

<!-- END COMPONENT: root/SQRT_TAIL_AND_BORDER_BANDS.md -->

<!-- BEGIN COMPONENT: mixed/UNIVERSAL_PAIR_TRANSFER.md -->
# Universal actual-pair detection with a jumping local conormal

2026-12-08 JST. Paper mathematics, with an exact linear-algebra verifier.
This continues the actual shared-factor mixed-arm route. It does not prove
general mixed-arm injectivity or add an original Friedland case. No claim
of historical novelty is made.

The frozen dependencies are
`next_round/mixed/ACTUAL_MIXED_RELATIVE_POSITION.md`, especially its
Proposition 2, and `next_round/root/OPENNESS_TRANSFER.md`. All maps below
use the same actual long-factor pairs and the original conormal equations.
No independently generic receiver plane is introduced.

## 1. A universal pair criterion, including excess source dimensions

Let W and Q be finite-dimensional complex vector spaces, let d >= 1, and
let P0,P1: W -> Q. Define P(lambda) = P0 + lambda P1 and

\[
\begin{aligned}
T_d:W^{\oplus d}&\longrightarrow Q^{\oplus(d+1)},\\
(v_0,\ldots,v_{d-1})&\longmapsto
(P_0v_0,\ P_0v_1+P_1v_0,\ldots,
 P_0v_{d-1}+P_1v_{d-2},\ P_1v_{d-1}).
\end{aligned}
\tag{1}
\]

**Theorem 1.** The following are equivalent, without assuming dim W = d.

1. For every subspace S of W of dimension at most d, there is a lambda
   in C for which P(lambda)|S is injective.
2. There is no nonzero vector polynomial v(lambda) in W[lambda] of
   degree at most d-1 satisfying P(lambda)v(lambda) = 0.
3. T_d is injective.

If dim W >= d, it is enough in condition 1 to test d-planes.
Allowing all homogeneous first components x0 e0 + x1 e1 gives the same
condition: a nonzero full minor is nonzero on an open subset of the
projective line and therefore also somewhere on the affine chart x0=1.

**Proof.** Conditions 2 and 3 are equivalent by taking coefficients of
P(lambda)v(lambda). If v is a nonzero polynomial as in condition 2, its
coefficient span S has dimension at most d. The restriction P(lambda)|S
has a nonzero kernel over C(lambda). Every maximal minor of this
restriction is consequently the zero polynomial; it is never injective
at any lambda. This includes the finitely many lambda at which the chosen
polynomial vector itself might vanish. Thus condition 1 implies 2.

Conversely, suppose condition 1 fails on a subspace S of dimension s <= d.
The restricted pencil has normal rank rho < s. If rho = 0, any nonzero
constant vector in S gives a polynomial kernel. Otherwise choose rho
independent columns and rho rows with a nonzero determinant, and add a
further column. The signed rho-minors give a nonzero polynomial relation.
It holds on all rows because the normal rank is rho. Every coefficient has
degree at most rho <= s-1 <= d-1. This contradicts condition 2. Finally,
any subspace of dimension less than d extends to a d-plane when
dim W >= d. QED.

The coefficient-span step is essential. Merely knowing that P(lambda)
has rank at least d does not imply this universal assertion.

### A sharp size filter

Put n = dim W and q = dim Q. Theorem 1 requires

\[
dn\le(d+1)q.
\tag{2}
\]

In an application with q = d+s, s >= 0, write n = d+e. Then

\[
e\le s+1+\left\lfloor\frac{s}{d}\right\rfloor.
\tag{3}
\]

In particular, with no receiver slack (q=d), the special pair kernel can
have at most **one** dimension in excess of the desired generic dimension.
This rules out candidate specializations before calculating a determinant.
It is a necessary filter, not a sufficient condition.

The bound is attainable for abstract pencils. Let W=C^(d+1), Q=C^d, and

\[
P(\lambda)(v_0,\ldots,v_d)
=(v_1-\lambda v_0,\ldots,v_d-\lambda v_{d-1}).
\tag{4}
\]

Every polynomial kernel vector is f(lambda)(1,lambda,...,lambda^d).
A nonzero one has degree at least d. Hence T_d is injective, while the
full pencil W -> Q can never be injective. For every proper subspace S
of dimension at most d some lambda detects S. This example shows that the
universal property can survive an actual drop of source dimension; it is
not equivalent to injecting the entire special source. **No assertion is
made that (4) has been realized by the original shared-factor constraints.**

## 2. Raw actual matrices: openness without choosing a basis of the kernel

Let mu vary in an irreducible actual-factor parameter space. Work on an
affine chart on which the long-arm target is a fixed vector space H.
Let E be a fixed pair-group ambient conormal space and

\[
C_\mu:E\longrightarrow F,\qquad W_\mu=\ker C_\mu.
\]

C_mu contains all original first-only and own-full-point equations. Its
rank is allowed to jump. Let

\[
M_{0,\mu},M_{1,\mu}:E\longrightarrow H
\]

be regular extensions of the actual mixed contraction maps for a fixed
basis of the two-dimensional first-factor group. Only their restriction
to W_mu is needed. Such extensions exist on a long-factor chart: project
the two ambient contraction covectors to the fixed chart representatives
of the annihilators of y_* and z_*. On W_mu the omitted radial values are
zero by the first-only equations, so this is the original intrinsic map.

Suppose the actual maps from the other groups, with their mixed first
components fixed as part of mu, have a regular matrix

\[
R_\mu:V\longrightarrow H,
\]

where V is fixed. To obtain this formulation from their own conormals,
choose a nonzero maximal minor for each other group's constraint matrix
on a constant-rank open and use its regular kernel basis. This assumption
does **not** keep the pair kernel dimension constant.

Define a fixed-size regular matrix

\[
\begin{aligned}
\mathcal J_{d,\mu}: E^{\oplus d}\oplus V^{\oplus(d+1)}
&\longrightarrow F^{\oplus d}\oplus H^{\oplus(d+1)},\\
(\mathbf v,\mathbf u)&\longmapsto
\bigl((C_\mu v_i)_{i=0}^{d-1},\
 M_{0,\mu}v_0-R_\mu u_0,\
 M_{0,\mu}v_1+M_{1,\mu}v_0-R_\mu u_1,\ldots,\
 M_{0,\mu}v_{d-1}+M_{1,\mu}v_{d-2}-R_\mu u_{d-1},\
 M_{1,\mu}v_{d-1}-R_\mu u_d\bigr).
\end{aligned}
\tag{5}
\]

All occurrences of C, M0, M1 and R use the same entries of the original
matrices. No occurrence is assigned independent coefficients.

**Theorem 2.** At a fixed mu, injectivity of (5) is equivalent to both:

* R_mu is injective;
* every subspace S of W_mu of dimension at most d is detected, modulo
  im R_mu, by some actual pair component e0+lambda e1.

Consequently this universal joint-detection property is Zariski open,
even when dim W_mu drops under unrestricted actual-factor deformation.

**Proof.** If R_mu has a nonzero kernel, set all v_i=0 and put a nonzero
kernel vector in a single u_i; this gives a nonzero kernel of (5).
When R_mu is injective, first impose C_mu v_i=0 and project the remaining
equations to Q_mu=H/im R_mu. The kernel of (5) is naturally isomorphic to
the kernel of the coefficient map (1) for

\[
P_i=\pi_{\operatorname{im}R_\mu} M_{i,\mu}|_{W_\mu}.
\]

Each lift u_i is unique. Theorem 1 now proves the asserted equivalence.
Full column rank of the fixed regular matrix (5) is an open condition.
Thus no arbitrary choice of quotient coordinates, and no constant-rank
assumption for C_mu, is required. QED.

This is a concrete pair-pencil counterpart of the projective-incidence
properness argument in `OPENNESS_TRANSFER.md`. That argument also proves
openness by parameterizing all S inside ker C_mu. Here (5) packages the
same universal property into one rank test. The changing quotient Q_mu
is handled by the actual R_mu columns, rather than being frozen as an
unrelated generic plane.

### Consequence for a shared-factor witness

Assume all of the following are verified on the **same actual parameter
space**.

1. At one actual tuple mu0, the other groups have their desired generic
   local dimensions, their actual joint map R_mu0 is injective, and
   J_(d,mu0) is injective.
2. There is a nonempty open on which dim W_mu <= d. For the floor
   allocations this is supplied by the exact local pair formula.
3. The constant-rank charts for the other groups contain mu0, and the
   parameter space and chart under consideration are irreducible.

Then the J-injectivity open intersects the local expected-rank open.
At a point of this intersection, Theorem 1 detects the entire pair kernel
with one actual pair component, and the original joint map is injective.
The resulting nonzero maximal minor is a rational function of the same
actual factors; clearing the chart denominators gives a nonzero original
determinant polynomial. This is a sufficient theorem for a general
construction, **not** a proof that its first hypothesis holds for all the
remaining Friedland formats.

The other local dimensions in hypothesis 1 must not be silently allowed
to jump: a fixed regular kernel basis for R was used. One can instead
impose their original constraints on each u_i in (5), using fixed ambient
spaces, but then the criterion injects their entire special kernel. In a
tight mixed count this precludes an excess dimension in those other
kernels. To permit simultaneous excesses in several groups one needs the
multi-Grassmannian universal property below, or another genuine argument.

## 3. The appropriate simultaneous property and a coordinate obstruction

For each group G let W_G(mu) be the original local conormal. Fix desired
dimensions d_G >= 0. A sufficient universal property at a special tuple is:

> For every tuple of subspaces V_G contained in W_G(mu), with
> dim V_G <= d_G, some tuple of actual mixed first components makes the
> original joint mixed map injective on their direct sum.

The choices of mixed components may depend on the whole tuple of subspaces.
This property is open under arbitrary common-factor deformation. Indeed,
for each dimension tuple use the closed incidence variety

\[
\{(\mu,(V_G)_G):C_{G,\mu}V_G=0\text{ for every }G\}
\subset M\times\prod_G\operatorname{Gr}(s_G,E_G).
\]

Its projection is projective. The noninjective locus for every actual
mixed-component choice is closed (equivalently take a finite good-open
subcover of the special projective fiber). Properness then gives an open
neighborhood avoiding it. Intersect the finitely many dimension tuples
0<=s_G<=d_G. This is exactly the proof of the frozen openness theorem on a
product of Grassmannians. It includes zero-dimensional and empty fibers.

The following gives a sharp obstruction to proving that property at the
most straightforward coordinate specialization.

**Theorem 3 (coordinate-product classification, one mixed mark).** Suppose
all common long-factor pairs, including the mixed pair, are coordinate
products. Own first factors are arbitrary. Write the mixed pair as
(e_p,f_q). Then the local conormals have a direct cell decomposition

\[
W_G=\bigoplus_{r,s} U_{G,r,s}\otimes e_r^*\otimes f_s^*,
\qquad U_{G,r,s}\subset A_G^*.
\tag{6}
\]

The mixed cell (p,q) is zero. The remaining mixed target has one coordinate
line for each cell in

\[
\mathcal S=\{(r,q):r\ne p\}\ \cup\ \{(p,s):s\ne q\}.
\]

Assume dim W_G >= d_G for every active group d_G>0. The simultaneous
universal property is equivalent to all three conditions:

1. Every active group has U_(G,r,s)=0 outside S.
2. At every star cell, at most one active group has nonzero U_(G,r,s).
3. If d_G>=2, then dim U_(G,r,s)<=1 for every star cell.

**Proof.** Because every own long vector is coordinate, each original
long-arm equation constrains only the first-factor covector in its cell.
Each first-only equation sets its entire marked cell to zero. Hence (6)
holds, with no hidden relation between distinct cells. At a star cell
the mixed map evaluates alpha in U_(G,r,s) at x_G, giving a scalar times
that cell's single target coordinate; every off-star cell maps to zero
for all x_G.

An off-star nonzero vector is never detected, proving necessity of 1.
If two active groups occupy a star cell, choose a nonzero vector from
each coefficient space. Their two-dimensional direct sum always maps to
one line. Extend their one-dimensional source spaces to the specified
d_G-planes if necessary; injectivity remains impossible. This proves 2.
If one group with d_G>=2 has a coefficient space of dimension at least
two, choose a two-plane in that cell and extend it if necessary. The
same one-line obstruction proves 3.

For sufficiency, each group with d_G>=2 has at most one source line per
nonzero cell. Choose x_G outside the finitely many annihilator
hyperplanes of these lines. Its mixed map is then injective on the
**entire** W_G. For d_G=1, a chosen nonzero source vector has some nonzero
cell coefficient alpha; choose x_G with alpha(x_G) nonzero, so its line
is detected. Different active groups have disjoint target-coordinate
supports by 2, so their images are independent. The choices for the
different first-factor groups are independent actual components of the
same mixed first vector. QED.

**Corollary.** If every active d_G>=2, coordinate universal detection is
equivalent to existence of an actual mixed map injective on

\[
\bigoplus_{G:\,d_G>0} W_G(\mu_0),
\]

the entire special direct sum of the **active** local kernels. It therefore
cannot exploit a drop of active local kernel dimensions under deformation
to avoid constructing that active-sum special witness. The universal
property says nothing about a group with d_G=0: its special kernel may be
nonzero. To infer injectivity on the special sum of **all** local kernels,
one must additionally prove W_G(mu0)=0 for every inactive group. Generic
vanishing of those kernels is not sufficient for that special-point claim.

This is a limitation of this coordinate universal-detection approach,
not an obstruction to generic mixed-arm rank. It does not apply to a
nongeneric long-factor tuple with genuine noncoordinate relations, or to
a transfer using only a proper subvariety of attainable kernel limits.
It also does not prevent a useful transfer in which inactive kernels vanish
after deformation: the corollary leaves those special kernels unrestricted.

### Negative control: an inactive kernel can jump

Take B=C=C^4, one active pair group with d_active=2, and one inactive
singleton group with d_inactive=0. Use six actual marked pairs: the mixed
pair (e0,f0), active own pairs (e1,f1),(e2,f2),(e3,f3), and two inactive
own pairs both equal to (e1,f1). The active own first vectors are
(1,0),(0,1),(1,1); both singleton first vectors are 1.

The active special kernel has precisely the six star cells, each with a
one-dimensional coefficient space. At mixed component (1,2) every such
line evaluates nontrivially. Thus the entire active kernel is injected,
and in particular the universal condition for all its at-most-two-planes
holds. The inactive special kernel has dimension six: its row 1 and
column 1 vanish, and the remaining diagonal cells (0,0),(2,2),(3,3) vanish,
leaving six off-diagonal cells. The special combined source has dimension
12 and the mixed target dimension is 6, so it cannot be injected.

The inactive desired dimension zero is its actual generic dimension,
not just an arbitrary label. The singleton generic formula is
[(4-2)^2-(6-2)]_+=0. The active pair generic formula is
[2*4^2-3*(4+4)-2*(6-3)]_+=2. Thus both desired dimensions are compatible
with the common generic parameter space, while the inactive kernel jumps
at this coordinate tuple. The verifier reconstructs both special kernels
from the original shared-factor equations and checks these dimensions.

## 4. Immediate implications for the pair/quadruple allocations

In a square format put H0=m^2-r and L=2m-2. The already proved local
formulas give, on their exact-rank opens,

\[
\delta_2=[2H_0-Lt_2]_+,
\qquad \delta_4=[4H_0-Lt_4]_+.
\]

Both positive dimensions are even, and hence at least two. Therefore
Theorem 3's corollary applies to every pair/quadruple-only active residual
configuration with one mixed mark. In the frozen 4+3+2 stress family the
triple's desired generic residual is zero, so the corollary applies to
the **active pair/quadruple sum**. To conclude that the whole special
kernel is injected, the triple kernel must also be proved zero at that
same special tuple. The generic value zero alone does not prove this.
If a triple has a one-dimensional desired residual, that active group
must be treated separately; the at-least-two corollary is not asserted
for it.

For the recorded stress family a=9, even m>=70, the frozen values are

\[
\delta_4=46,\quad d=\delta_2=m+22,\quad
q=L-46=2m-48,
\]

so s=q-d=m-70 and floor(q/d)=1. The pair transfer can only use a special
pair kernel of dimension at most

\[
d+(s+1)=2m-47.
\]

At m=70 its excess is at most one. These are filters for the proposed
construction, not new ranks; the a=9 family already had prior all-width
results. For an arbitrary one-mark allocation, use the actual total
dimension of the other injective group maps in q=L-dim(im R), not the
ambient dimension of a hypothetical generic receiver plane.

## 5. What remains mathematically open

The positive advance here is the exact universal pair criterion and its
fixed-size actual-matrix deformation transfer. It permits a jumping pair
conormal and identifies how much jump a potential construction can afford.
The coordinate classification explains why the easiest specialization
cannot provide that improvement without already injecting the special
**active** pair/quadruple kernel sum. It does not impose or imply special
vanishing of inactive groups, and a transfer can still exploit their
vanishing on the generic open.

The missing general step is an actual common-factor construction for which
(5) has full column rank on the permitted dimension budget, while the
other local conormals and their joint map meet the stated hypotheses.
Equivalently, one must establish the required nonzero actual determinant,
or use a less restrictive attainable-limit incidence argument. An abstract
pencil satisfying (4), generic independent matrix entries, individual
group injectivity, or a finite list of matrix samples does not supply that
step. No general original case coverage is claimed.

## Pinned dependencies

* `next_round/mixed/ACTUAL_MIXED_RELATIVE_POSITION.md`: actual maps,
  exterior-coefficient criterion, bounded polynomial-kernel certificate,
  and the already recorded stress-family dimensions.
* `next_round/root/OPENNESS_TRANSFER.md`, SHA256
  `3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24`:
  properness transfer including jumping kernels. Its projective/proper
  inputs are Stacks Project tags 01WC and 01W0.
* `continuation/boundary/sources/EXACT_PAIR_RECTANGULAR.md`: exact actual
  pair conormal formula, including dependent outside evaluations.
* `next_round/mixed/sources/QUADRUPLE_SATELLITE_PROOF.md`, pinned source
  Git blob `25a939eca6d6d8f61020276bed7ea2bb128b4ba1`: exact quadruple
  local formula, promotion ranges, and original floor allocations.

The proof uses no assertion that a prior proposal or a formal proof
assistant submission has been accepted. The general assigned parent
remains open.
<!-- END COMPONENT: mixed/UNIVERSAL_PAIR_TRANSFER.md -->

<!-- BEGIN COMPONENT: geometry/NU3_TRANSFER_LIMITS.md -->
# What the larger nu1 theorem does and does not transfer to nu3

2026-12-08 JST. This is a limitation analysis of two particular constructions,
not an obstruction to the existence of general nu3 actual-head detectors.
The frozen equations and the frozen old nu3 lift are unchanged.

## 1. The deformation theorem does not change the core width

For a width-two head with core width \(h\), the radial elimination leaves
\(a\nu\) free strip columns, where

\[
\nu=2h-a+2.
\]

At \(a=2s+1\), changing \(h=s\) to \(h=s+1\) changes \(\nu\) from one
to three and the column count from \(a\) to \(3a\). It also introduces
the conormal tensor sectors with one or both long factors in the new
coordinate. The proper-relative-Grassmannian theorem in
`next_round/root/OPENNESS_TRANSFER.md` holds with fixed ambient tensor and
strip spaces. It allows a mixed core kernel to jump within those spaces;
it does not by itself compare these two different width models.

Thus the square-root surplus theorem in
`SQRT_SURPLUS_UNIVERSAL_DETECTORS.md` cannot simply be renamed a nu3 theorem.
An actual homogeneous rank witness and detection of the new conormal
directions are both necessary.

## 2. Exact rank obstruction in the old zero-E-tail lift

Section 5 of the frozen
`next_round/geometry/sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`
(original Git blob `52fb2523512efc953fce06af485ef3be0426ccae`) uses

\[
N=a-5,\qquad d=\gamma-1
\]

ordinary slices, a \(d\)-plane \(W\subset\mathbb C^N\) of first
covectors, and \(N/2\) E-only rows \(Y\) annihilating \(W\). Its extra
coordinate has zero pure tails on these ordinary slices. The two E-strip
eliminations require the square matrices

\[
\begin{bmatrix}Y\\YD\end{bmatrix},\qquad
\begin{bmatrix}Y\\YD^2\end{bmatrix}
\tag{1}
\]

to be invertible. Since every row of \(Y\) belongs to the
\((N-d)\)-dimensional space \(W^\perp\),

\[
\operatorname{rank}\begin{bmatrix}Y\\YD^j\end{bmatrix}
\le2(N-d),\qquad j=1,2.
\tag{2}
\]

Put \(\rho=(a-3)/2\). If \(\gamma>\rho\), then \(2d>N\), and each
matrix in (1) has nullity at least

\[
2d-N=2\gamma-a+3=2(\gamma-\rho)>0.
\tag{3}
\]

The ordinary E-strip variables do not enter the ordinary star equations or
the disjoint special five-slice gadget. Consequently their two families
together leave at least \(4(\gamma-\rho)\) homogeneous kernel dimensions.
No choice of the rows \(Y\), including nongeneric ones, can remove them
within that construction.

Equivalently, the transverse conditions \(W\cap D^jW=0\) used by that
lift are impossible when \(2d>N\). This is an exact dimension obstruction,
not merely a failure of its stated incidence estimate. It explains why a
larger ordinary scalar detector alone does not extend that old nu3 lift to
the square-root surplus range.

## 3. Removing the common first reserve does not complete the proof

If new E-only mixed rows are allowed outside \(W^\perp\), the bound (2)
need not apply. This is a legitimate larger actual-factor family. However,
the old fixed-point proof used the common first reserve to force all
invariant bad planes into its coordinate lower ideals. Dropping that
support condition removes the premise of that particular reduction. The
new family needs a fresh universal detector argument; generic homogeneous
rank alone does not establish it.

There is also a direct failure of the simplest padding attempt. Start with
a nu1 head at surplus \(\gamma_1\), embed its old long cores as codimension
one hyperplanes, set all new E tails to zero, and add \((a+1)/2\) actual
mixed points with both long factors equal to E. The new nu3 surplus is

\[
\gamma_3=\gamma_1+2.
\tag{4}
\]

Suppose that the extra equations eliminate all \(2a\) E-strip unknowns.
For a conormal tensor supported entirely in the old long core, every forcing
term in the E-only equations is zero: the radial forcing uses zero E tails,
and both E-only mixed core-tail terms contract an E factor. The old-core
columns therefore have zero components in the two additional residual rows.
Their residual rank is at most \(\gamma_1\), uniformly over this padded
head family.

The old mixed-core conormal embeds in the new one: an old-core tensor
annihilates all added E-only core tangents automatically. It has dimension
greater than \(\gamma_3\) in the ranges under discussion. Every
\(\gamma_3\)-plane lying in that old conormal is therefore missed by the
naive padded family. This remains true even if the extra first rows are
unrestricted. It is an obstruction to this zero-tail padding construction,
not to a construction allowing nonzero new tails or more general new long
mixed factors.

The alternative of adding only \((a-1)/2\) E-only marks changes the surplus
to \(\gamma_1-2\). It provides just \(2a-2\) E-strip equations for
\(2a\) variables. With zero E tails and the same separation, its
homogeneous kernel has dimension at least two, so it does not give an
admissible head either.

## 4. The precise remaining obligation

A useful nu3 extension must make new strip variables interact with enough
actual mixed equations while retaining detection of the old conormal sector
and the new E-arm sectors. Nonzero new tails, more general mixed long
factors, a new local gadget with a larger surplus ratio, or a different
fixed-point classification are possible directions. None is supplied by the
fixed-ambient openness theorem or by the larger nu1 result alone.

Accordingly, the new nu1 theorem improves its own width parity. The already
proved both-parity tail remains a separate frozen result until a valid
opposite-parity extension or another exact transfer is proved.
<!-- END COMPONENT: geometry/NU3_TRANSFER_LIMITS.md -->

<!-- BEGIN COMPONENT: baseline/PROOF.md -->
# Friedland square parent: unrestricted deformation and a linear-error tail

2026-12-08 JST. Complete integrated paper proof and separately scoped mixed-map continuation. The original assigned parent is not fully solved; no geometric Lean proof is claimed. See README.md for the exact new range.

Every component below is included verbatim. Its internal relative paths are relative to the component location stated in the heading.


---

## Component 1: root/PARENT_QUANTIFIERS_AND_GRID.md

SHA256 `a50e7b5fb6c4b9268a542b2db368198213a7465256b40c6e029ec1be5f92c2b4`.

<!-- BEGIN COMPONENT: root/PARENT_QUANTIFIERS_AND_GRID.md -->
# From the actual tangent span to the assigned bounded square parent

2026-12-08 JST. This note records the exact bridge used by the new tail
theorems. It does not alter the assigned parent or infer it from a weaker
surplus statement. All tensor spaces are over the complex numbers.

The pinned parent source has Git blob
`bc73a94c5ea4f7cc354ad490763be63b21276e26`; an unchanged copy is supplied
as `sources/ASSIGNED_PARENT_CONTEXT.lean`. The relevant statement is its H2,
corresponding to
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.

## 1. Definitions

For positive integers a,m,r and actual factors
`x_t in C^a`, `y_t,z_t in C^m`, define the linear tangent map

\[
\begin{aligned}
\mathcal T_{x,y,z}:\bigoplus_{t=1}^r
(\mathbb C^a\oplus\mathbb C^m\oplus\mathbb C^m)
&\longrightarrow\mathbb C^a\otimes\mathbb C^m\otimes\mathbb C^m,\\
(u_t,v_t,w_t)_t&\longmapsto
\sum_t(u_t\otimes y_t\otimes z_t+
x_t\otimes v_t\otimes z_t+x_t\otimes y_t\otimes w_t).
\end{aligned}
\tag{1}
\]

`Spans(a,m,m,r)` means that some actual factors make (1) surjective.
Its dual is injective precisely when the only trilinear form annihilating
all three tangent arms at every marked point is zero. This is the conormal
formulation used in the head/core proofs.

The critical count and ambient dimension are

\[
r=R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\qquad N=am^2.
\tag{2}
\]

The denominator is the dimension of the tangent space at a nonzero
rank-one tensor: the three arms share two radial redundancies.
Friedland's Theorem 3.4 identifies the least point count with a surjective
tangent map with the generic tensor rank; Corollary 3.7 gives the lower
bound in (2). The square specialization of his Conjecture 5.1 is the
target generic-rank formula.

Primary source: Shmuel Friedland, *On the generic and typical ranks of
3-tensors*, arXiv:0805.3777v5, Theorem 3.4, Corollary 3.7, Conjecture 5.1,
<https://arxiv.org/pdf/0805.3777v5>.

## 2. The finite-grid witness follows from the original matrix

Suppose some complex actual factors make (1) surjective. Its coordinate
matrix has N rows and `r(a+2m)` columns. Select a nonzero N-square minor.
Every matrix entry is either zero or a product of two original factor
coordinates. Consequently its determinant is a nonzero polynomial P in
the original factor coordinates of total degree at most `2N`. Its degree
in each variable is also at most `2N`.

A polynomial whose degree in each variable is at most d cannot vanish
on all of `{0,1,...,d}^L` unless it is zero. Proof is by induction on L:
for each fixed choice of the first `L-1` variables, a univariate polynomial
of degree at most d has d+1 roots, so all its coefficients vanish on the
smaller grid; induction then kills every coefficient polynomial.

Apply this elementary lemma with `d=2N`. Some original factor tuple with
every coordinate in `{0,1,...,2N}` makes P nonzero. At this tuple (1)
remains surjective. These bounded coordinates are chosen once for the
format `(a,m)`, before choosing any tensor T. Therefore

\[
\exists x,y,z\text{ with coordinates in }\operatorname{Fin}(2N+1),
\quad\forall T,\quad\exists u,v,w:
\mathcal T_{x,y,z}(u,v,w)=T.
\tag{3}
\]

This is exactly the order of the existential and universal quantifiers in
the pinned parent. It is stronger than allowing the original factors
`x,y,z` to depend on T. The vectors `u,v,w` in (3) may depend on T, as the
parent permits. No finite-grid exhaustive search is necessary for this
existence argument.

## 3. Scope of this continuation

The new tail theorems prove `Spans` at the exact count (2), using actual
shared mixed points, literal head equations, and nonempty open
intersections. Section 2 then proves the bounded witness statement (3)
in those stated ranges. No extra marked point is deleted from an
overlarge witness to reach the critical count.

The parent also imposes `3<=a<=m`, the critical-range inequality,
the exclusion of odd square widths at a=3, a!=5, a!=6, and `(a,m)!=(7,8)`.
All new unbounded theorems have odd a>=13 or a>=49 and widths much larger
than a; their numerical range is compatible with those hypotheses.
This does not establish the parent's remaining smaller widths for
unbounded a. It also does not assert a Lean kernel proof of (1)--(3).

The project retains separate earlier results for even first dimensions
and the previously closed small odd dimensions. Those results have not
been silently replaced by the present tail theorem or relabeled as new.
<!-- END COMPONENT: root/PARENT_QUANTIFIERS_AND_GRID.md -->

---

## Component 2: root/OPENNESS_TRANSFER.md

SHA256 `3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24`.

<!-- BEGIN COMPONENT: root/OPENNESS_TRANSFER.md -->
# Universal actual-head detection is open under unrestricted core deformation

2026-12-08 JST. This is a new argument in the current research continuation.
It uses the existing actual-head detector theorems as hypotheses. It does
not assert that a finite collection of matrix samples proves those hypotheses.
All varieties and vector spaces are over the complex numbers. Pairings are
algebraic bilinear pairings, without complex conjugation.

## 1. The fixed ambient formulation

Let `M` be an irreducible variety of actual mixed core factors. No fixed
support restriction is imposed on this variety. Let `E,W,R` be fixed finite
dimensional vector spaces, with `dim W=D` and `dim R=D+gamma`, where gamma
is a positive integer. Let

\[
C_\mu:E\longrightarrow F,\qquad K_\mu=\ker C_\mu
\]

be a matrix with regular entries in the mixed tuple mu. The dimension of
`K_mu` is allowed to jump. For each fixed actual pure head p, use actual
matrices

\[
H_{\mu,p}:W\longrightarrow R,\qquad
B_{\mu,p}:E\longrightarrow R.
\tag{1}
\]

Their entries are regular on a neighborhood of every point under discussion.
It suffices to have such matrices on a fixed nonzero radial-minor chart for
that p. A block is admissible when H is injective. On that open the intrinsic
residual map is

\[
S_{\mu,p}:K_\mu\longrightarrow R/\operatorname{im}H_{\mu,p},
\qquad v\longmapsto B_{\mu,p}v\bmod\operatorname{im}H_{\mu,p}.
\tag{2}
\]

In particular the number D is a fixed number of strip columns, not merely
the rank observed at a special tuple. Thus injection on a d-plane V is
exactly

\[
\operatorname{rank}H_{\mu,p}=D,
\qquad \operatorname{rank}[H_{\mu,p},B_{\mu,p}|_V]=D+d.
\tag{3}
\]

No arbitrary Grassmannian-valued residual map is substituted for (1).

## 2. Openness theorem, including dimension jumps

**Theorem.** Suppose that at one actual tuple mu0, for every subspace
`V subset K_mu0` of dimension at most gamma, some admissible actual head p
has `S_mu0,p` injective on V. Then the same statement holds for every mu in
a nonempty Zariski open subset of M containing mu0. Consequently any other
nonempty open in M, including an expected-core-rank open, intersects this
universal-detection open.

It is enough initially to assume that `dim K_mu0>=gamma` and every
gamma-plane is detected: any smaller plane extends to a gamma-plane in
`K_mu0` and is detected by the same head.

**Proof.** For each integer `0<=d<=gamma`, form the incidence variety

\[
\mathcal G_d=
\{(\mu,V)\in M\times\operatorname{Gr}(d,E):C_\mu V=0\}.
\tag{4}
\]

This is closed: on the Grassmannian the condition is the zero locus of
the bundle map from the tautological subbundle induced by C. Its projection
`pi_d:G_d -> M` is projective, hence proper and closed. This construction
requires neither constant rank of C nor a vector bundle with fibers K_mu.
For d=0 the Grassmannian is a point, G_0=M, and the good condition is
simply admissibility of a head. This includes the case K_mu0=0 without
an implicit assumption that some positive-dimensional fiber is nonempty.

For every fixed actual head p, (3) defines an open subset of G_d wherever
its chart is defined. At mu0 these opens cover the projective fiber
`Gr(d,K_mu0)`. A finite subcover supplies heads `p_1,...,p_L`. Intersect
their finitely many admissibility and chart neighborhoods in M, all of
which contain mu0. On the resulting neighborhood U, let B_d be the
complement in `G_d|_U` of the union of these good rank opens. It is closed.
Since the restriction of pi_d remains proper, `pi_d(B_d)` is closed in U.
It does not contain mu0. Its complement is therefore an open neighborhood
of mu0 on which every d-plane in the actual core kernel has one of these
fixed actual-head witnesses. If the fiber is empty the assertion is simply
vacuous, and the same argument still applies. Intersect the resulting
neighborhoods for the finitely many d. This proves the theorem. Irreducibility
of M gives the final intersection assertion. QED.

The only external geometric input in this proof is that a projective
morphism is proper and a proper morphism is universally closed. References:
The Stacks Project, tags [01WC](https://stacks.math.columbia.edu/tag/01WC)
and [01W0](https://stacks.math.columbia.edu/tag/01W0).

### What is and is not transferred

The property transferred is `for every residual subspace, some actual head
detects it`. The head may depend on the subspace. No claim is made that one
head detects every gamma-plane, which would usually be impossible. A finite
set of heads covers the relevant Grassmannian; successive different heads
may be chosen when stacking blocks. The proof does not assert that the
special support subspaces, the simplified monomial formulas, or the
dimension of the special core kernel persist under deformation.

If only rho independent residual rows have been proved, the theorem transfers
only rho-row detection. It does not upgrade rho to gamma when rho<gamma.

## 3. Why the width-two model satisfies the formulation

Let `A,B,C` have dimensions a,h,h and

\[
M=( (A\setminus\{0\})\times(B\setminus\{0\})
       \times(C\setminus\{0\}) )^k,
\qquad E=A^*\otimes B^*\otimes C^*.
\tag{5}
\]

The full three-arm core tangent at a mixed point `(x_l,y_l,z_l)` is

\[
A\otimes y_l\otimes z_l+
x_l\otimes B\otimes z_l+
x_l\otimes y_l\otimes C.
\]

Its annihilation equations, for all k points, define the polynomial matrix
C_mu. Thus K_mu is the entire actual core conormal.

Fix one pure width-two head containing a pure first-factor basis, head
parameters, and core tails. In that basis the literal one-slice conormal
representation and radial equations are (5)-(6) of the pinned
`EXTENDED_CORE_BORDER_AND_SCHUR.md`. Before radial elimination there are
`D0=a(2h+1)` strip/corner unknowns, `a(a-1)` radial equations, and `4k`
mixed-head equations. Set

\[
\nu=2h-a+2,\qquad \gamma=4k-a\nu.
\]

The raw homogeneous map has D0 columns and

\[
a(a-1)+4k=D_0+\gamma
\]

rows. The core-forcing columns are obtained from the same literal equations,
including both mixed core-tail correction terms. They are linear in the
core form and polynomial in mu once the fixed pure basis is chosen. This
raw matrix is already a valid instance of (1).

Alternatively freeze a nonzero full-row-rank radial minor of this fixed head.
Radial elimination leaves `a nu` free strip columns and `4k` rows. The radial
coefficients depend only on the frozen pure head, not on mu. Therefore this
chart and the fixed number `D=a nu` remain valid under unrestricted mixed
deformation. Both descriptions give exactly the same quotient rank condition.
They do not omit core-tail correction terms outside the special support.

The prior Borel theorem applies to the full K_mu0 at a fixed restricted
tuple, not just to its fully unused tensor sector. The unused sector enters
only to classify a hypothetical fixed point in the projective bad locus.
Once every lower-ideal plane has an actual detector at the same tuple, that
bad locus is empty in the entire Grassmannian of K_mu0. This verifies the
universal premise needed in Section 2.

## 4. Expected core rank on the unrestricted family

**Lemma.** If

\[
1\le k\le a,\qquad k-1\le(h-1)^2,
\tag{6}
\]

then generic actual mixed factors have tangent dimension

\[
k(a+2h-2),\qquad
Z:=\dim K_\mu=ah^2-k(a+2h-2).
\tag{7}
\]

**Proof.** Take independent first factors `e_1,...,e_k`. On each of the
`a-k` inactive first slices, the first tangent arms span the k marked
products `y_l tensor z_l`. These products are generically independent.
On the active slice i, its own two long arms span the matrix tangent
`B tensor z_i + y_i tensor C`, of dimension `2h-1`. The other `k-1`
products are generically independent in

\[
(B/\langle y_i\rangle)\otimes(C/\langle z_i\rangle),
\]

whose dimension is `(h-1)^2`. To verify nonemptiness of each such rank open,
fix the own nonzero pair, choose any `k-1` distinct quotient coordinate
products, and lift their two factors. Condition (6) allows this choice.
Every required pair-independence and quotient-rank condition is a nonempty
open in the same irreducible product of long-factor spaces, so they all
hold simultaneously. The slice rank sum is

\[
(a-k)k+k(2h-1+k-1)=k(a+2h-2).
\]

Each single-point tangent has dimension `a+2h-2`; the displayed value is
the maximal possible sum. A nonzero maximal minor proves that it holds
on a nonempty open of the unrestricted actual-factor space M. QED.

This is an unrestricted core calculation. It is compatible with failure of
expected rank on a smaller fixed-support family. In particular, the old
star-core deficit `a(k-1)` and the old pair-core reserve inequalities are
not necessary hypotheses after the openness transfer.

## 5. Stacking and the exact critical count

Assume a full-gamma universal detector is known at some tuple, with the
actual-head family of Section 3, and assume (6). Intersect the transferred
universal-detection open with the expected-core-rank open. For the resulting
common tuple, successive actual blocks reduce every current residual kernel
S by `min(gamma,dim S)`. Thus q blocks give core conormal dimension

\[
[Z-q\gamma]_+.
\tag{8}
\]

The finite determinant witnessing this stack is a nonzero polynomial on the
irreducible full actual-factor parameter space. Intersect its open with the
cross-head reconstruction opens from the pinned extended-core proof. These
cross-head coefficients are commutator matrices and do not acquire new
conditions on the core form when tails are nonzero. All blocks therefore
use the same mixed tuple and genuine rank-one factors in the original
tensor format.

Writing

\[
m=h+2q,\qquad r=aq+k,
\]

direct expansion gives the exact identity

\[
\gamma q-Z=r(a+2m-2)-am^2.
\tag{9}
\]

At the critical count `r=ceil(am^2/(a+2m-2))`, the right side is nonnegative,
so (8) is zero. This conclusion uses both the full-gamma theorem and the
unrestricted deformation; it is not justified by the old rho-only result
when rho<gamma.

The specific old detector range, new boundary extension, parity thresholds,
and remaining unproved widths are recorded separately. This general transfer
theorem by itself is not a proof of the entire assigned Friedland parent.
<!-- END COMPONENT: root/OPENNESS_TRANSFER.md -->

---

## Component 3: bands/UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md

SHA256 `7c6a7d91231a9c634e399558c1f2f482e0359a0d3510ce9bbcdff34b8e204310`.

<!-- BEGIN COMPONENT: bands/UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md -->
# Unrestricted deformation: audit and an exact linear-error square tail

2026-12-08 JST. Independent audit of the root's properness argument and its
arithmetic consequences. The old full-surplus detectors suffice for the main
theorem here. No new maximal-reserve determinant is assumed in Sections 1–5.
This proves a stated tail of the original square parent; it does not settle
all widths or supply a geometric Lean theorem.

The source snapshot is `main` commit
`042f31c8f89d9b3c4906a3b42063079875451b36`, ledger
`5922768b7cc4a26b8ca3d50aee2533eca06d16ec`.
See `SOURCE_PROVENANCE.json` for source paths and hashes. The source
`EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`, Sections 3, 5, and 6.3, explicitly
provides full-surplus detectors in both parities for
\(0<\gamma\le s-3\), with the appropriate congruence. The earlier
fixed-point criterion is for every subspace of the entire core conormal,
not only its fully reserved sector.

## 1. Properness audit: the quantifiers that matter

Let \(M\) be the irreducible affine space of all ordered actual mixed
factor triples in dimensions \((a,h,h)\). Let \(E\) be the fixed dual
core tensor space. The core equations give a polynomial bundle map
\(T_\mu:E\to F\), and \(K_\mu=\ker T_\mu\). There is no
constant-rank assumption on \(T_\mu\).

For a positive integer \(\gamma\), set

\[
\mathcal G=\{(\mu,V)\in M\times\operatorname{Gr}(\gamma,E):
T_\mu(V)=0\}.
\tag{1}
\]

This is closed: it is the zero locus of the tautological rank-\(\gamma\)
subbundle map to \(F\). The projection \(\pi:\mathcal G\to M\)
is projective. The assertion remains true when \(\dim K_\mu\) jumps.

Fix an actual pure head block \(p\) in a radial-elimination chart. The
chart denominator depends only on the pure head data, so it remains
nonzero when \(\mu\) varies. Let \(H_p(\mu)\) be the homogeneous
strip matrix, with \(c\) columns, and \(Q_p(\mu)|_V\) the actual
core response on the tautological plane. Define

\[
U_p=\{(\mu,V)\in\mathcal G:
\operatorname{rank}H_p(\mu)=c,
\ \operatorname{rank}[H_p(\mu),Q_p(\mu)|_V]=c+\gamma\}.
\tag{2}
\]

Both conditions are open. They express injection of the homogeneous map
and injection of the induced map from \(V\) to its \(\gamma\)-dimensional
cokernel. No arbitrarily chosen Schur entries occur. Using all admissible
pure blocks and all radial charts, \(U=\bigcup_pU_p\) is open in
\(\mathcal G\). Thus \(B=\mathcal G\setminus U\) is closed and
\(\pi(B)\) is closed in \(M\).

If one fixed tuple \(\mu_0\) has the universal detector property

\[
\forall V\in\operatorname{Gr}(\gamma,K_{\mu_0}),\quad
\exists p\quad \operatorname{rank}(\mathcal S_p|_V)=\gamma,
\tag{3}
\]

then \(\mu_0\notin\pi(B)\). Consequently (3) holds throughout the
nonempty Zariski open \(M\setminus\pi(B)\) of the unrestricted mixed
parameter space. Equivalently, a finite pure-block subcover exists on the
projective fiber over \(\mu_0\), and those frozen blocks still cover
all relevant planes on a neighborhood in \(M\).

The fixed-tuple Borel theorem in the pinned source supplies exactly (3).
It does not merely supply one detector for each vector, a single selected
plane, or independent detectors using different final mixed tuples. That
distinction is essential.

There is one qualification: if \(\dim K_\mu<\gamma\), (3) is vacuous.
In the present application we intersect with an expected-core open on
which \(\dim K_\mu=Z>\gamma\). Every smaller residual subspace can
then be extended to a \(\gamma\)-plane in the same \(K_\mu\).
Thus every residual \(S\) admits an actual block of rank
\(\min(\gamma,\dim S)\), and successive blocks have stack rank
\(\min(\gamma q,Z)\). Their nonzero minors coexist with the original
cross-head reconstruction opens on the irreducible pure-block parameter
space. A point is not deleted from an overlarge witness anywhere in this
argument.

The geometric fact used is that a projective morphism is proper and thus
universally closed: Stacks Project, [Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
and [Tag 01W0](https://stacks.math.columbia.edu/tag/01W0).

## 2. The unrestricted expected-core open exists in both parities

Let

\[
a=2s+1\ge13,\qquad \nu\in\{1,3\},\qquad
h_\nu=(a-2+\nu)/2,\qquad
0<\gamma\le s-3,\qquad \gamma\equiv-a\nu\pmod4,
\]

and put \(k=(a\nu+\gamma)/4\). Then \(k<a\). Generic actual first
factors are therefore independent in the unrestricted first factor.
Also

\[
k-1\le(h_\nu-1)^2.
\tag{4}
\]

For example, using \(\gamma\le(a-7)/2\), eight times the difference
in (4) is at least \(2a^2-15a+33\) for \(\nu=1\), or
\(2a^2-11a+17\) for \(\nu=3\). Both quadratics are strictly positive.

Normalize the mixed first factors to distinct basis vectors. In an
unmarked first slice the \(k\) long products span \(k\) dimensions.
In a marked slice the own matrix tangent contributes \(2h-1\)
dimensions, and the other \(k-1\) actual products have independent
images in the \((h-1)^2\)-dimensional quotient by that tangent.
The marked slice has dimension \(k+2h-2\). These finitely many product
rank opens intersect, yielding

\[
\boxed{\dim T_{\rm core}=k(a+2h-2),\qquad
Z=ah^2-k(a+2h-2).}
\tag{5}
\]

This is an actual-factor argument; no generic subspace or pair-capacity
substitution is used. Intersect its nonempty open with the transferred
detector open from Section 1. One unrestricted mixed tuple now has both
the full detector property and the expected core dimension.

This explains precisely why the old fixed-support core inequalities are
unnecessary for the new theorem. Their restricted-model bounds remain
correct but do not constrain this unrestricted intersection.

## 3. Exact parity tails using only the old detectors

Define

\[
C=a(a-2)^2,\qquad
G_\nu=\max\{g>0:g\le s-3,\ g\equiv-a\nu\pmod4\}.
\tag{6}
\]

Both caps exist for every odd \(a\ge13\). Put

\[
K_\nu=(a\nu+G_\nu)/4,\qquad
Z_\nu=ah_\nu^2-K_\nu(a+2h_\nu-2),
\]

\[
\boxed{M_\nu=h_\nu+2\left\lceil Z_\nu/G_\nu\right\rceil.}
\tag{7}
\]

**Theorem.** For every integer \(m\ge M_\nu\) with
\(m\equiv h_\nu\pmod2\), the original tangent map spans at exactly

\[
\boxed{R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil}
\tag{8}
\]

actual points. In particular both parities are covered for every

\[
\boxed{m\ge M_{\rm direct}:=\max(M_1,M_3)-1.}
\tag{9}
\]

**Proof of the point count.** For \(m=h+2q\), \(r=aq+k\), and
\(\gamma=4k-a\nu\), direct expansion gives

\[
4Z=C-\gamma(2a+\nu-4),\qquad
r(a+2m-2)-am^2=\gamma q-Z.
\tag{10}
\]

At (7) the slack is \(G_\nu\lceil Z_\nu/G_\nu\rceil-Z_\nu\),
which lies in \([0,G_\nu-1]\). The denominator is larger than
\(G_\nu\), so this count is precisely the ceiling in (8).

At every later width of this parity, the critical surplus is the least
integer in its residue class above \(C/(a+2m-2)\). It stays positive
and never increases. Thus it is one of \(G_\nu,G_\nu-4,\ldots\),
down to its smallest positive residue. Each such surplus satisfies the
old detector hypotheses, the unrestricted core hypotheses in Section 2,
and \(\gamma q-Z=\sigma\ge0\). The actual stack therefore spans
at this width's own critical point count. This argument handles all
integer carries; it does not extend one fixed \(k\) beyond its ceiling
interval.

Finally, \(M_1\) and \(M_3\) have opposite parity. The integer one
below their maximum belongs to the other already covered parity, proving
(9). \(\square\)

The bound \(Z/\gamma>s^2\) used in Section 1 follows directly from
(10), \(\gamma<a/2\), and \(a\ge13\):

\[
\frac Z\gamma>
\frac{(a-2)^2}{2}-\frac{2a-1}{4}>s^2.
\tag{11}
\]

In particular \(Z>\gamma\), and all block counts are positive.

## 4. The new error term is linear in the first dimension

Write \(j=s\bmod4\). The exact caps are

| \(j\) | \(a\bmod8\) | \(G_1\) | \(G_3\) |
|---:|---:|---:|---:|
|0|1|\(s-5\)|\(s-3\)|
|1|3|\(s-4\)|\(s-6\)|
|2|5|\(s-3\)|\(s-5\)|
|3|7|\(s-6\)|\(s-4\)|

For any \(G=G_\nu\), (7) is the least integer of parity \(h_\nu\)
at least

\[
T(G)=\frac{C}{2G}-\frac{a-2}{2}.
\tag{12}
\]

Thus \(T(G)\le M_\nu<T(G)+2\). Since
\(G_\nu\ge(a-13)/2>0\) for \(a\ge17\), (9) gives the explicit bound

\[
\boxed{M_{\rm direct}<
a^2+\frac{17}{2}a+123+\frac{1573}{a-13}.}
\tag{13}
\]

For example, the simpler sufficient condition

\[
\boxed{a\ge17\text{ odd},\qquad
m\ge\left\lceil a^2+\frac{17}{2}a+517\right\rceil}
\tag{14}
\]

covers both parities, because \(1573/(a-13)\le1573/4<394\).
The exact formula (7) is preferable for specific \(a\).

Consequently the original-square tail has the uniform form
\(m\ge a^2+O(a)\), improving the preceding proved
\(a^2+\sqrt{7/2}\,a^{3/2}+O(a)\) sufficient tail. This comparison
uses the pinned project result, not a literature-priority assertion.

## 5. An additional improvement from the already proved width-one border

The exact width-one criterion states

\[
\operatorname{Border}(a,m,1,r,l)
\iff2r\ge(a-l)(2m-l+1),\qquad1\le l\le a\le m.
\tag{15}
\]

For a proved \(\nu=1\) source, write \(m=s+2q\),
\(r=aq+k\). Adding \(l=s+1\) points has budget excess

\[
2r-s(2m-s)=2q+2k-s^2>0
\tag{16}
\]

by (11). At these widths, the critical one-width increment is either
\(s\) or \(s+1\). Indeed the unrounded rank increases by

\[
\frac a2-\frac{C}{2D(D+2)}\in(s,s+1),
\tag{17}
\]

because (11) makes \(D>a^2-2\), hence \(C<D(D+2)\).
The target surplus differs from the source surplus by \(-2\) or
\(+2\), respectively.

When \(j=1,2\), \(G_3=G_1-2\). At an opposite-parity target after
\(M_1\), either its critical surplus is at most \(G_3\), so Section 3
applies directly, or it is \(G_1+2\). In the latter case its predecessor
has surplus \(G_1\) and the critical increment is \(s+1\), so
(15)–(16) apply at precisely the critical count. For \(j=0,3\), the
direct cap \(G_3=G_1+2\) already makes \(M_3<M_1\).

It follows that an entirely old-input improved consecutive start is

\[
\boxed{M_{\rm border}=
\begin{cases}
M_1-1,&j=0,3,\\
M_1,&j=1,2.
\end{cases}}
\tag{18}
\]

This still has a worst-case coefficient \(17a/2\), but gives the
individual residue-class linear coefficients
\(13/2,9/2,5/2,17/2\), respectively, followed by \(O(1)\).
The four different ceilings are handled by (7) and (18), not replaced
by an asymptotic count.

## 6. Conditional arithmetic for the new maximal-star work

This section is only an interface for the concurrent geometric proof.
If full \(\nu=1\) detectors are additionally proved at
\(\gamma=s-1\) when \(j=0\), and at \(\gamma=s-2\) when
\(j=3\), then in every class one may choose

\[
G_*=G_3+2=(s-1,s-4,s-3,s-2)\quad\text{for }j=0,1,2,3.
\tag{19}
\]

All lower allowed \(\nu=1\) levels are already covered by the old
detector theorem. Let

\[
M_*=s+2\left\lceil
\frac{as^2-((a+G_*)/4)(a+2s-2)}{G_*}\right\rceil.
\tag{20}
\]

The same properness/core argument and Section 5 then cover every
\(m\ge M_*\). Since \(G_*\ge(a-9)/2\),

\[
\boxed{M_*<a^2+\frac92a+52+\frac{441}{a-9}.}
\tag{21}
\]

For \(a\ge49\), the simpler sufficient bound is
\(m\ge\lceil a^2+9a/2+64\rceil\). This is conditional on the two
new detector statements just identified; Sections 1–5 do not depend on
them.

## 7. Executed checks and remaining scope

`check_deformation_tail.py` checks the integer formulas, first critical
counts, subsequent carry levels, first-factor/core inequalities, the
opposite-parity border cases, and the exact cap table using integer
arithmetic. Its output is `DEFORMATION_TAIL_CHECKS.json`.
The theorem's universal content is the proof above, not an extrapolation
from these checks.

No new dense original Jacobian, geometric Lean compilation, official
submission, arbitrary-plane replacement, or point-deletion inference is
used. The original square parent outside these tails remains open at
the scope of this note. Small dimensions already closed by earlier
project results are not presented as newly solved.
<!-- END COMPONENT: bands/UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md -->

---

## Component 4: geometry/HIGHER_OVERFLOW_FORMULA.md

SHA256 `9998dc413006487d662975a2415601de8f89fab796890e90b27b28eacb03c5c6`.

<!-- BEGIN COMPONENT: geometry/HIGHER_OVERFLOW_FORMULA.md -->
# All inherited overflow degrees at the sparse interpolation nodes

2026-12-08. This is a characteristic-zero calculation for the actual radial
functional. It extends, rather than replaces, the first-two-overflow identity
in the frozen source `continuation/boundary/sources/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md`
(Git blob `02fe959a108b774e65d0322438464e2f3eaacc64`). The literal equations are
those of `continuation/boundary/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`
(Git blob `4de8cff192e6416b8e4f0ffe8ad3154809bb13c4`).

## 1. Definition of the actual functional

Let

\[
a=2s+1,\qquad s\ge4,\qquad Q_a(T)=T^a+T-1.
\]

Use all roots of \(Q_a\) as nodes. They are nonzero and have distinct squares.
Indeed, a repeated root would satisfy both \(aT^{a-1}+1=0\) and
\(T=a/(a-1)>0\), which is impossible. For odd \(a\),
\(Q_a(T)+Q_a(-T)=-2\), excluding opposite roots.

Fix one node \(t\), and let \(P_t(X)=Q_a(X)/(X-t)\). The formal low-degree
functional from the pinned source is

\[
L_t(X^d)=
\begin{cases}
1,&d=0,\\
-t,&d=1,\\
0,&2\le d\le s,\\
(-1)^{d-s-1}t^d,&d\ge s+1.
\end{cases}
\]

The **actual** functional of the evaluations at the other \(a-1\) nodes is

\[
\ell_t(f)=L_t(\operatorname{rem}_{P_t}f).
\tag{1}
\]

In particular, formal high-degree values cannot be substituted without
performing this remainder operation. Below, every identity is in
\(\mathbb Q[t]/(t^a+t-1)\), so it holds at every node simultaneously.

## 2. Exact high moments

Write \(m_d=\ell_t(X^d)\). The low moments agree with \(L_t\) through
\(d=a-2\). At the next degree the pinned first-overflow formula gives

\[
m_{a-1}=-1-\mathbf1_{s\text{ even}}t^{a-1}.
\tag{2}
\]

Every other node is a root of \(Q_a\); hence the actual functional obeys

\[
m_{a+n}=m_n-m_{n+1} \qquad(n\ge0).
\tag{3}
\]

Consequently the only further nonzero moments needed by any pair of inherited
reserved tails are

\[
m_a=1+t,\qquad m_{a+1}=-t,\qquad
m_{a+n}=0\quad(2\le n\le s-3).
\tag{4}
\]

The range in (4) ends at degree \(3s-2\), the maximum product degree of the
inherited tails. No assertion about moments beyond the required range is
being substituted for their actual values.

## 3. Closed response formula

Let

\[
p=s+1+b,\quad 0\le b\le s-2,\quad 3\le L\le s+1,
\quad N=p+L-2,
\]

and put

\[
c(b,L)=\left\lfloor\frac{L+(b\bmod2)}2\right\rfloor-1.
\]

With \(D_t f(X)=(f(X)-f(t))/(X-t)\), the exact response is

\[
\boxed{\ell_t(D_tX^p D_tX^L)=
\begin{cases}
c(b,L)t^N,&N\le a-2,\\[2pt]
\bigl(c(b,L)-\mathbf1_{s\text{ odd}}\bigr)t^{a-1}-1,&N=a-1,\\[2pt]
\left(\lfloor s/2\rfloor-\lfloor b/2\rfloor\right)t^N,&N\ge a.
\end{cases}}
\tag{5}
\]

The last coefficient is positive: \(b\le s-2\). For the first line,
\(c(b,L)>0\) whenever \(L\ge4\); when \(L=3\), it is positive exactly when
\(b\) is odd. The middle coefficient may be zero, but the constant term is
always \(-1\); this column must not be deleted.

### Proof of the last line

The product has expansion

\[
D_tX^pD_tX^L=\sum_{d=0}^{N} C_d t^{N-d}X^d,
\]

where \(C_d\) counts the pairs \((u,v)\) with
\(0\le u<p,0\le v<L,u+v=d\). Since \(p\ge L\), this is the usual
increasing, constant, decreasing sequence. At every \(d\ge a-1\) it is
on the decreasing part:

\[
C_d=N-d+1.
\]

The formal functional gives \(c(b,L)t^N\), by the finite alternating sum
already proved in the pinned source. Set \(r=N-a\ge0\). The contribution
of the formal moments with \(d\ge a-1\) is

\[
(-1)^{s-1}\left\lceil\frac{r+2}{2}\right\rceil t^N.
\tag{6}
\]

By (2)--(4), their actual contribution is

\[
\begin{aligned}
&-(r+2)t^{r+1}
-\mathbf1_{s\text{ even}}(r+2)t^N
+(r+1)t^r(1+t)-rt^r\\
&\hspace{12pt}=\bigl(1-\mathbf1_{s\text{ even}}(r+2)\bigr)t^N,
\end{aligned}
\tag{7}
\]

where \(t^a=1-t\) was used. For \(r=0\), the last term of the first
line is zero, so the calculation also covers the first high overflow.
Subtracting (6) and adding (7) changes the formal coefficient to

\[
\begin{cases}
c(b,L)-\lfloor r/2\rfloor,&s\text{ even},\\
c(b,L)-\lceil r/2\rceil,&s\text{ odd}.
\end{cases}
\]

Substituting \(r=b+L-s-2\) and separating the parity of \(b\) reduces
both expressions to \(\lfloor s/2\rfloor-\lfloor b/2\rfloor\), proving
the last line of (5). The first two lines follow directly from the low
moments and (2).

## 4. Conversion to the literal mixed-head columns

For a reserved-reserved tensor with first covector \(\alpha\), the actual
starred radial relation is

\[
q_i(*)=t_i^{-3}p_i(*)+
\alpha_i t_i^{-3}\ell_{t_i}(D_{t_i}X^pD_{t_i}X^L).
\]

After \(p_i(*)=t_i^3v_i\), the inhomogeneous column is therefore

\[
\begin{bmatrix}0\\0\\X\operatorname{diag}(f)\alpha\\
XD^2\operatorname{diag}(f)\alpha\end{bmatrix},
\qquad
f_i=t_i^{-3}\ell_{t_i}(D_{t_i}X^pD_{t_i}X^L).
\tag{8}
\]

The two mixed core-tail terms vanish for these tensors because both long
covectors annihilate the star marks. They do not vanish for a tensor using
a star covector. For the latter case the exact formula from the same pinned
source, for \(3\le L\le s-1\), is

\[
\alpha\otimes b_*^*\otimes\chi_L
\quad\longmapsto\quad
\begin{bmatrix}0\\0\\-XD^{L-2}\alpha\\0\end{bmatrix}.
\tag{9}
\]

The fourth row in (9) is zero because its radial term and its actual
core-tail correction cancel. Formula (9), rather than (8), is required
in the full-face argument in `FULL_GAMMA_STAR_CORE.md`.

## 5. Reproducibility and scope

`verify_higher_overflow.py` checks (2)--(5) by exact polynomial arithmetic,
using the independent recurrence of remainders modulo \(P_t\), and records
the finite tested range in `HIGHER_OVERFLOW_CHECKS.json`. Those computations
are controls for transcription and signs. The proof above supplies the
all-dimensional statement.

The roots of \(Q_a\) are used to establish nonempty detector opens. They
do not restrict the final actual-factor parameter family to these nodes,
and the identities here make no direct claim about a whole stacked tensor
system or about the original Friedland conjecture.
<!-- END COMPONENT: geometry/HIGHER_OVERFLOW_FORMULA.md -->

---

## Component 5: geometry/FULL_GAMMA_STAR_CORE.md

SHA256 `aaeea0cad1c4871ec6e02a237e071fd2f7d9b9036affba6f099c6036a4ede286`.

<!-- BEGIN COMPONENT: geometry/FULL_GAMMA_STAR_CORE.md -->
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
<!-- END COMPONENT: geometry/FULL_GAMMA_STAR_CORE.md -->

---

## Component 6: geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md

SHA256 `89bcac76494fa6e19fc1d32a93c6c58ca35eee5f7447ea9a4ac000bba03b4ce6`.

<!-- BEGIN COMPONENT: geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md -->
# The one-overflow remainder and the complete lower-surplus range

2026-12-08. This is a separate extension of the now-frozen
`FULL_GAMMA_STAR_CORE.md`; it does not change that note's statement or proof.
All factors and equations have their original meanings. The actual radial
overflow source is Git blob `02fe959a108b774e65d0322438464e2f3eaacc64`,
and the ordinary detector source is Git blob
`52fb2523512efc953fce06af485ef3be0426ccae`, both recorded in
`continuation/SOURCE_MANIFEST.json`.

## 1. The remaining congruence class

Let

\[
a=2s+1\equiv7\pmod8,\qquad a\ge15,\qquad
\rho=s-1,\qquad \gamma=s-2,\qquad k=(3s-1)/4.
\tag{1}
\]

Thus \(4k-a=\gamma\). The core width is \(h=s\), and the mixed long
factors initially equal the same stars as in the full-surplus proof.
There are \(k\) independent mixed first factors.

**Proposition.** Every \(\gamma\)-plane in the actual star-core conormal
admits an injective actual residual detector. The property persists on a
nonempty open of unrestricted mixed tuples and may be imposed together
with expected core rank \(k(a+2s-2)\).

The only new case compared with the ordinary cutoff is a projected Ferrers
diagram with \(\gamma=s-2\) cells. It has only one interpolation overflow.

## 2. Reduction to the one-index first-overflow plane

Use the Borel group fixing the actual mixed first span pointwise, as in
Section 3 of `FULL_GAMMA_STAR_CORE.md`. Its first complement has dimension
\(a-k\ge\gamma\). A fixed \(\gamma\)-plane therefore has its first
covectors in the annihilator of the mixed span. A star-direction cell in
either long factor would force \(\rho+1=s>\gamma\) cells by lower
closure, so every fixed plane is reserved-only.

For a \(\gamma\)-cell lower ideal \(I\), let \(J\) be its long-factor
projection and let \(n=|J|\). If \(n\le s-3\), the pinned ordinary
group/scaling argument has its exact degree hypothesis \(s\ge n+3\)
and supplies all \(\gamma\) detector rows. Its group-capacity condition
\(5\gamma\le3a\) and the first-annihilator dimension bound both hold.

If \(n=\gamma=s-2\), every first index is zero. For Ferrers row lengths
\(\lambda_b\), set \(e_b=\sum_{v<b}\lambda_v\), assign Y powers
\(s+1+e_b\), and assign Z powers \(4+l\) to its columns. These powers fit
the actual inherited tail lists: both used offsets are at most \(s-3\).
The product degrees run once through

\[
s+3,s+4,\ldots,2s=a-1.
\]

All formal scalar coefficients are positive. After rescaling the normal
columns, the actual response space at the roots of \(Q_a(T)=T^a+T-1\)
is

\[
F=\left\langle T^s,T^{s+1},\ldots,T^{a-5},
\ dT^{a-4}-T^{-3}\right\rangle,
\qquad d=c-1,
\tag{2}
\]

where \(c\) is the actual positive first-overflow coefficient. The value
\(d=c-1\) uses that \(s\equiv3\pmod4\) is odd. This is the exact
first-overflow formula, not a formal high-degree substitution.

Multiplying by \(T^3\) gives the independent polynomials

\[
T^{s+3},\ldots,T^{a-2},\quad dT^{a-1}-1.
\]

They have degree less than \(a\), so their node evaluations are independent,
including when \(d=0\). Thus \(\dim F=s-2=\gamma\).

## 3. An infinite range from projective incidence

Take \(\alpha_0=\mathbf1\), \(U=\langle\mathbf1\rangle\), and choose
the \(k\) rows of \(X\) in \(U^\perp\). The actual augmented equations
are

\[
XD^3v=XD^4v=X(v+P)=XD^2(v+P)=0,
\qquad P\in F.
\tag{3}
\]

The rank-stratum argument of Section 5 of `FULL_GAMMA_STAR_CORE.md`, now
with \(\ell=1\), has bounds

\[
\begin{array}{c|c}
\text{rank modulo }U & \text{projective dimension bound}\\\hline
4&a+\gamma-1\\
2\text{ or }3&\gamma+7\\
1&5\\
0&\text{empty}.
\end{array}
\]

The last assertion uses that \(1,T,T^2\) are independent node-evaluation
vectors, so \(U\cap DU=U\cap D^2U=0\). Write \(s=4u+3\); then
\(\gamma=4u+1\), \(k=3u+2\), and

\[
2k-\gamma=2u+3.
\]

For \(u\ge3\), equivalently \(a\ge31\),
\(\gamma+7<2k\) and \(5<k\). Every stratum has dimension strictly less
than the number of conditions it imposes on the ordered rows of \(X\).
Therefore generic \(X\) makes (3) injective. The full augmented rank
\(a+\gamma=4k\) also forces \(\operatorname{rank}X=k\).

This is an arbitrary-dimensional proof for the whole infinite progression
\(a\equiv7\pmod8\), \(a\ge31\).

## 4. Exact bases at a=15 and a=23

The script `verify_one_overflow_bases.py` supplies the two smaller dimensions
outside that incidence estimate. It uses integer nodes \(1,\ldots,a\)
and the exact general-node overflow formula from the pinned source, including
all elementary-symmetric corrections. For each dimension it checks every
integer coefficient

\[
1\le c\le\lceil s/2\rceil.
\]

This is a superset of all possible positive coefficients of the final cell
of any of the Ferrers assignments above. All normal columns are rescaled
by their individual nonzero coefficients. The first covector is exactly
\(\mathbf1\), and every row of \(X\) annihilates it.

The run produced ten nonzero \((a+\gamma)\)-square minors, with no retries.
The exact residues, deterministic seeds, minor row indices, and matrix hashes
are in `ONE_OVERFLOW_BASE_CERTIFICATES.json`. The matrices have homogeneous
rank \(a\) and augmented rank \(a+\gamma\).

These are characteristic-zero certificates. Keep the sampled first
\(a-1\) coordinates of each row as integers and set the last coordinate to
minus their integer sum. Evaluate the same exact rational overflow formulas
at the same integer nodes. Their denominators are powers of the nonzero
nodes, all invertible modulo \(1000003\). The nonzero modular determinant
therefore proves a nonzero rational determinant.

All possible fixed ideals are now detected for (1). Independent mixed
first factors and selected annihilator covectors can be transported to the
same fixed ordered tuple. The Borel argument proves the star-core assertion;
the proper relative-Grassmannian argument in Section 8 of
`FULL_GAMMA_STAR_CORE.md` proves its unrestricted mixed deformation. Expected
core rank is available because \(k\le a\) and \(k-1\le(s-1)^2\).

## 5. Consequence: every lower positive surplus at a>=49

For arbitrary odd \(a=2s+1\ge49\), set

\[
G=s-1+(s\bmod4).
\]

For **every** positive integer \(\gamma\) satisfying

\[
\gamma\le G,\qquad a+\gamma\equiv0\pmod4,
\tag{4}
\]

the \(\nu=1\), \(h=s\), \(k=(a+\gamma)/4\) actual head family has the
universal full-\(\gamma\) detector property on a nonempty open of
unrestricted mixed tuples. It can be combined with expected core rank and
the original reconstruction opens.

To check that these cases are exhaustive, write \(j=s\bmod4\). The maximum
\(\gamma=G\) is Theorems 1--2 of `FULL_GAMMA_STAR_CORE.md`. The next allowed
value is \(G-4=s+j-5\). For \(j=0,1,2\), this is already at most
\(s-3\), so every lower value is in the pinned ordinary range. For \(j=3\)
the next value is \(s-2\), exactly Proposition (1); every value below it
is at most \(s-6\), again ordinary. No intermediate remainder has been
skipped.

Thus for (4), with
\(Z=as^2-k(a+2s-2)\), \(m=s+2q\), and \(r=aq+k\), the resulting residual
kernel has dimension \([Z-\gamma q]_+\), and

\[
\gamma q-Z=r(a+2m-2)-am^2.
\]

Full span follows whenever this \(r\) is the original critical count.
This remains a statement with the displayed width parity \(m\equiv s\pmod2\)
and the actual remainder range (4); conclusions for the other parity or a
claimed width threshold require the separate parent arithmetic and the
corresponding detector family.
<!-- END COMPONENT: geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md -->

---

## Component 7: bands/MAXIMAL_SURPLUS_TAIL_COROLLARY.md

SHA256 `5a05b62b4585bb728d43ea3e2e53a926a70176f0a14455073102a1aab5f8db61`.

<!-- BEGIN COMPONENT: bands/MAXIMAL_SURPLUS_TAIL_COROLLARY.md -->
# Maximal-surplus parity tail and a both-parity quadratic tail

2026-12-08 JST. This is a separate corollary of the now-frozen new detector
theorems. It leaves the old-input proof
`UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md` unchanged. All span
claims refer to the original tangent map over \(\mathbb C\) at exactly
the critical number of actual rank-one tensor points.

## 1. Frozen dependencies and definitions

The following current-round sources were read and pinned by SHA-256:

| Source | SHA-256 |
|---|---|
| `../geometry/FULL_GAMMA_STAR_CORE.md` | `aaeea0cad1c4871ec6e02a237e071fd2f7d9b9036affba6f099c6036a4ede286` |
| `../geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md` | `89bcac76494fa6e19fc1d32a93c6c58ca35eee5f7447ea9a4ac000bba03b4ce6` |
| `../root/OPENNESS_TRANSFER.md` | `3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24` |
| `UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md` | `7c6a7d91231a9c634e399558c1f2f482e0359a0d3510ce9bbcdff34b8e204310` |

The old \(\nu=3\) detector is
`sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`, Section 5, Git blob
`52fb2523512efc953fce06af485ef3be0426ccae`. The exact width-one border is
`sources/EXACT_BORDERS.md`, Git blob
`90486327b5579ad4a636ad67c55373fa6623e8bb`.

Let

\[
a=2s+1\ge49\text{ be odd},\qquad j=s\bmod4\in\{0,1,2,3\},
\qquad C=a(a-2)^2,
\]

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\tag{1}
\]

For \(m=s+2q\), put \(k=R_a(m)-aq\) and
\(\gamma=4k-a\). The exact critical identities are

\[
\gamma(a+2m-2)-C=4\sigma,
\quad\sigma=R_a(m)(a+2m-2)-am^2,
\quad0\le\sigma<a+2m-2.
\tag{2}
\]

Hence \(\gamma\) is the smallest positive integer in the residue
\(-a\pmod4\) at least \(C/(a+2m-2)\). It decreases, possibly by
carries, as \(m\) increases through this parity.

## 2. Every lower remainder is included

Set

\[
\boxed{G_{\max}=s-1+j.}
\tag{3}
\]

The full maximal-star theorem proves the universal actual detector at
\(\gamma=G_{\max}\). The next positive allowed surplus is
\(G_{\max}-4=s+j-5\). For \(j=0,1,2\) this is at most \(s-3\),
so every lower surplus is in the old ordinary range. For \(j=3\) it is
\(s-2\), covered by the separate one-overflow theorem; the following
surplus is \(s-6\) and all further ones are ordinary. Therefore for
every positive

\[
\gamma\le G_{\max},\qquad \gamma\equiv-a\pmod4,
\tag{4}
\]

the full \(\gamma\)-row universal detector persists on a nonempty
open of unrestricted mixed tuples.

For every such \(\gamma\), \(k=(a+\gamma)/4\le s\), since
\(k\le(3s+j)/4\le s\). Thus
\(k\le a\) and \(k-1\le(s-1)^2\). The expected-core open exists,
and its dimension is

\[
Z(\gamma)=as^2-\frac{a+\gamma}{4}(a+2s-2).
\tag{5}
\]

There is no vacuous small-kernel exception to the plane-extension argument:

\[
Z(\gamma)\ge s(2s-1)(s-1)>(s+2)s^2\ge\gamma s^2
\tag{6}
\]

for \(s\ge24\). The strict middle inequality is equivalent to
\(s^2-5s+1>0\). In particular \(Z(\gamma)>\gamma\).
The transferred full detector open meets this expected-core open.
The original cross-head reconstruction then yields span whenever
\(\gamma q\ge Z(\gamma)\).

## 3. Exact maximal-surplus tail for one parity

Define

\[
\boxed{M_{\max}=s+2\left\lceil
\frac{Z(G_{\max})}{G_{\max}}\right\rceil.}
\tag{7}
\]

**Theorem 1.** For every integer \(m\ge M_{\max}\) with
\(m\equiv s\pmod2\), the original tangent map spans at exactly
\(R_a(m)\) points.

Indeed \(4Z(\gamma)=C-\gamma(2a-3)\), and at (7) the slack is
\(G_{\max}\lceil Z(G_{\max})/G_{\max}\rceil-Z(G_{\max})\), between
zero and \(G_{\max}-1\). The count is exactly critical because its
denominator exceeds \(G_{\max}\). At every later width, the critical
surplus is positive and at most \(G_{\max}\). Section 2 supplies the
actual theorem for that width's own remainder, and

\[
\gamma q-Z(\gamma)=\sigma\ge0
\tag{8}
\]

proves full span. This checks all carries rather than retaining the same
\(k\) past its valid interval.

Equivalently, (7) is the least integer of parity \(s\) at least

\[
T(G_{\max})=\frac{C}{2G_{\max}}-\frac{a-2}{2}.
\tag{9}
\]

The four exact real thresholds before parity rounding are:

| \(j\) | \(T(G_{\max})\) |
|---:|---|
|0|\(a^2-3a/2+2+3/(a-3)\)|
|1|\(a^2-7a/2+2+1/(a-1)\)|
|2|\(a^2-11a/2+10-9/(a+1)\)|
|3|\(a^2-15a/2+26-75/(a+3)\)|

The rounding adds less than two. In particular the maximal-surplus parity
tail begins below \(a^2\) throughout the stated \(a\ge49\) range.
This is a result for one width parity, not yet a both-parity conclusion.

## 4. A both-parity tail using the inherited exact width-one border

Let \(G_3\) be the largest positive integer at most \(s-3\) with
\(G_3\equiv a\pmod4\), and put

\[
\boxed{G_*=G_3+2.}
\tag{10}
\]

Explicitly:

| \(j\) | \(G_3\) | \(G_*\) | Source for the top \(\nu=1\) level |
|---:|---:|---:|---|
|0|\(s-3\)|\(s-1\)|new maximal-star theorem|
|1|\(s-6\)|\(s-4\)|old ordinary detector|
|2|\(s-5\)|\(s-3\)|old ordinary detector|
|3|\(s-4\)|\(s-2\)|new one-overflow theorem|

All lower positive \(\nu=1\) levels are included by Section 2.
Define

\[
\boxed{M_*=s+2\left\lceil\frac{Z(G_*)}{G_*}\right\rceil.}
\tag{11}
\]

**Theorem 2.** For every integer \(m\ge M_*\), of either parity,
the original tangent map spans at exactly \(R_a(m)\) actual points.

The \(\nu=1\) parity follows from Section 3 with cap \(G_*\).
For the other parity, take a target \(m\ge M_*\), and let
\(u=m-1\), \(D_u=a+2u-2\). Its predecessor has the \(\nu=1\)
parity and is at least \(M_*\).

Since \(G_*\le s-1<a/2\), inequality (11) in the old-input note gives
\(q>s^2\) at the start and at all later source widths. Therefore
\(D_u>a^2-2\), and

\[
\frac{a(u+1)^2}{D_u+2}-\frac{au^2}{D_u}
=\frac a2-\frac{C}{2D_u(D_u+2)}\in(s,s+1).
\tag{12}
\]

Thus the critical increment is \(s\) or \(s+1\), and the target
surplus differs from its predecessor's by \(-2\) or \(+2\),
respectively.

If the target surplus is at most \(G_3\), the old \(\nu=3\) full
detector, unrestricted deformation, and expected-core calculation prove
it directly. Otherwise the target surplus is at least \(G_3+4=G_*+2\).
Its predecessor's surplus is at most \(G_*\), so (12) forces equality:
the source surplus is \(G_*\), the target surplus is \(G_*+2\),
and the critical increment is \(s+1\).

The inherited exact border criterion for \(l=s+1\) requires
\(2R_a(u)\ge s(2u-s)\). Writing \(u=s+2q\),
\(R_a(u)=aq+k\), its exact excess is

\[
2R_a(u)-s(2u-s)=2q+2k-s^2>0.
\tag{13}
\]

The border is therefore valid at precisely the required critical count.
It glues to the already proved source span on the common actual-factor
rank opens. This proves Theorem 2, including the width-one carry cases.
No inference from \(R_a(m)+1\) points is involved.

## 5. Explicit uniform bound and arithmetic controls

Equation (11) is the least integer of parity \(s\) at least
\(T(G_*)\), with rounding less than two. From
\(G_*\ge(a-9)/2\),

\[
\begin{aligned}
M_*&<\frac{a(a-2)^2}{a-9}-\frac{a-2}{2}+2\\
&=a^2+\frac92a+52+\frac{441}{a-9}\\
&<a^2+\frac92a+64\qquad(a\ge49).
\end{aligned}
\tag{14}
\]

Consequently the following simple both-parity bound holds:

\[
\boxed{a\ge49\text{ odd},\quad
m\ge\left\lceil a^2+\frac92a+64\right\rceil
\ \Longrightarrow\ \operatorname{Spans}(a,m,m,R_a(m)).}
\tag{15}
\]

The exact threshold (11) is usually smaller than (15).

`check_maximal_surplus_corollary.py` separately replays the maximal caps,
their complete lower-remainder classification, critical endpoints and
carries, the four real threshold expansions, the joint parity/border
cases, and (14), using exact integer or rational arithmetic. Its results
are in `MAXIMAL_SURPLUS_CHECKS.json`. These are arithmetic controls for
the displayed proof; the current geometric determinant and incidence
proofs remain the sources for the infinite detector statements.

The theorem does not cover every width \(m\ge a\), does not claim a
new literature priority result, and has not been translated into a
geometric Lean kernel proof. Earlier closed small dimensions remain
separate inherited results.
<!-- END COMPONENT: bands/MAXIMAL_SURPLUS_TAIL_COROLLARY.md -->

---

## Component 8: mixed/ACTUAL_MIXED_RELATIVE_POSITION.md

SHA256 `4301ee5ff2b125f1be2d3173dede0f32d245dbfaeda20e0b6aeb284b9c55e18e`.

<!-- BEGIN COMPONENT: mixed/ACTUAL_MIXED_RELATIVE_POSITION.md -->
# Actual mixed-arm relative position and a precise failed transfer

2026-12-08 JST. This note addresses the original joint map with shared actual
long-factor pairs. Its statements hold in arbitrary finite dimensions. It
does not assert that the required generic joint rank has now been proved.

## 1. The actual map and its parameter dependencies

Work over \(\mathbb C\). Fix actual pairs \((y_i,z_i)\in B\times C\), a direct
sum \(A=\bigoplus_G A_G\), and each group's own full marked first factors.
Let \(d_G=\dim A_G\), \(b=\dim B\), \(c=\dim C\), and \(L=b+c-2\).

The local conormal \(W_G\) consists of the trilinear forms in
\(A_G^*\otimes B^*\otimes C^*\) annihilating:

1. every first-only arm \(A_G\otimes y_i\otimes z_i\);
2. both long arms at each of group \(G\)'s own full marked points.

These are the original tensor equations, including any dependencies among the
marked \(y_i\)'s or \(z_i\)'s. We work on an open set where
\(\delta_G=\dim W_G\) is constant. At a mixed mark \(j\), put

\[
H_j=(B/\langle y_j\rangle)^*\oplus(C/\langle z_j\rangle)^*.
\]

For an actual first-factor component \(x\in A_G\), define

\[
M_{j,G}(x):W_G\longrightarrow H_j,\qquad
F\longmapsto \bigl(F(x,-,z_j),F(x,y_j,-)\bigr).
\tag{1}
\]

The first-only equations make (1) well defined. Its dependence on \(x\) is
linear, while its matrix entries inherit the same shared \((y_i,z_i)\) and
the equations defining \(W_G\). They are not independent indeterminates.

For \(k\) mixed marks, the remaining problem is injectivity of

\[
\Phi_{\mathbf x}:\bigoplus_G W_G\longrightarrow\bigoplus_{j=1}^k H_j,
\qquad
(F_G)_G\longmapsto
\left(\sum_G M_{j,G}(x_j^G)F_G\right)_j.
\tag{2}
\]

The previous promotion argument proves generic individual injectivity in its
stated local ranges, simultaneously on a common actual-factor open. Neither
that fact nor \(\sum_G\delta_G\le kL\) proves injectivity of (2).

## 2. Exact exterior-coefficient criterion

This criterion retains all dependencies in (1). It does not require an image
family to dominate a Grassmannian.

For each \(G\), put \(H=\bigoplus_jH_j\), and write

\[
N_G(\mathbf x_G):W_G\longrightarrow H,\qquad
N_G(\mathbf x_G)F=(M_{j,G}(x_j^G)F)_j.
\]

Choose a basis \(w_{G,1},\ldots,w_{G,\delta_G}\) of \(W_G\), and form the
homogeneous vector-valued polynomial

\[
\omega_G(\mathbf x_G)=
N_G(\mathbf x_G)w_{G,1}\wedge\cdots\wedge
N_G(\mathbf x_G)w_{G,\delta_G}
\in \bigwedge^{\delta_G}H.
\tag{3}
\]

For \(\delta_G=0\), set \(\omega_G=1\). Let \(C_G\) be the linear span of the
coefficient vectors of (3).

**Proposition 1.** There exists a tuple of actual mixed first factors for
which (2) is injective if and only if the wedge product map

\[
\bigotimes_G C_G\longrightarrow
\bigwedge^{\sum_G\delta_G}H
\tag{4}
\]

is nonzero.

**Proof.** The top exterior power of (2) is
\(\bigwedge_G\omega_G(\mathbf x_G)\). The variables \(\mathbf x_G\) belonging
to different groups are disjoint. Therefore its coefficients are exactly
the wedge products of one coefficient vector from each \(\omega_G\),
without cancellation between different tuples of monomials. It is a
nonzero polynomial precisely when (4) is nonzero. A nonzero polynomial over
\(\mathbb C\) is nonzero somewhere and on a nonempty Zariski open. Its
nonvanishing is precisely injectivity of (2). \(\square\)

Changing a basis of \(W_G\) multiplies (3) by a nonzero scalar, so the test is
intrinsic. The coefficient span also equals the span of all values of
\(\omega_G\): a linear functional annihilates all values exactly when it
annihilates every polynomial coefficient.

For one mixed mark, the number of possible monomial coefficients is

\[
\dim C_G\le {d_G+\delta_G-1\choose \delta_G}.
\tag{5}
\]

For a pair group this is at most \(\delta_G+1\), regardless of the dimension
of the target Grassmannian. For a quadruple it is at most
\({\delta_G+3\choose3}\). The image may therefore be highly constrained while
still satisfying (4).

The criterion applies over the rational function field of the common actual
long-factor coordinates and own marked first factors, on any constant-rank
chart for the \(W_G\)'s. Thus it is also an exact generic criterion. It does
**not** assert nonvanishing of (4) for the Friedland residuals; that is a
remaining mathematical obligation.

## 3. A pair-group criterion using its actual matrix pencil

Suppose there is one mixed mark and one pair group. Fix actual mixed
components for all other groups. Assume their sum map is injective, with
image \(U\subset H\). Write \(D=\dim W_2>0\), choose a basis \(e_0,e_1\)
of \(A_2\), and let

\[
P_0=\pi_U M_2(e_0),\qquad
P_1=\pi_U M_2(e_1):
W_2\longrightarrow Q=H/U.
\]

The pair component \(x=e_0+\lambda e_1\) gives the actual pencil

\[
P(\lambda)=P_0+\lambda P_1.
\tag{6}
\]

**Proposition 2.** The following conditions are equivalent:

1. for some actual pair component \(x\), its image is disjoint from \(U\)
   and \(M_2(x)\) is injective;
2. \(P(\lambda)\) has column rank \(D\) over \(\mathbb C(\lambda)\);
3. the following coefficient map is injective:

\[
\begin{aligned}
T_D: W_2^{\oplus D}&\longrightarrow Q^{\oplus(D+1)},\\
(v_0,\ldots,v_{D-1})&\longmapsto
(P_0v_0,\ P_0v_1+P_1v_0,\ldots,
P_0v_{D-1}+P_1v_{D-2},\ P_1v_{D-1}).
\end{aligned}
\tag{7}
\]

**Proof.** A nonzero full minor of the homogeneous pencil is nonzero on a
nonempty open of \(\mathbf P^1\), and hence at a finite \(\lambda\).
This proves equivalence of 1 and 2.

The kernel of (7) is the space of polynomial vectors

\[
v(\lambda)=v_0+\lambda v_1+\cdots+\lambda^{D-1}v_{D-1}
\]

such that \(P(\lambda)v(\lambda)=0\). Thus 2 implies 3.

Conversely suppose the normal rank is \(\rho<D\). If \(\rho=0\), any
nonzero constant vector gives a kernel element. Otherwise choose \(\rho\)
independent columns and \(\rho\) rows giving a nonzero determinant
\(\Delta(\lambda)\). Add a further column. Cramer's rule gives a relation
whose coefficient on this further column is \(\Delta\), and whose other
coefficients are signed \(\rho\times\rho\) minors. The relation holds on the
selected rows and, by normal rank \(\rho\), on every row over
\(\mathbb C(\lambda)\). All coefficients are polynomials of degree at most
\(\rho\le D-1\), and \(\Delta\ne0\). Hence (7) has nonzero kernel. \(\square\)

This is an elementary polynomial-kernel formulation of a standard matrix
pencil test; no novelty claim is made for the linear algebra.

### Avoiding any arbitrary choice of quotient coordinates

Let \(R:V\hookrightarrow H\) be the actual injective sum map of the other
groups, so \(U=\operatorname{im}R\). Formula (7) is equivalently the full
column rank of the actual block map

\[
\begin{aligned}
\widetilde T_D:
W_2^{\oplus D}\oplus V^{\oplus(D+1)}
&\longrightarrow H^{\oplus(D+1)},\\
(\mathbf v,\mathbf u)&\longmapsto
\bigl(M_2(e_0)v_0-Ru_0,\\
&\quad M_2(e_0)v_1+M_2(e_1)v_0-Ru_1,\ldots,\\
&\quad M_2(e_1)v_{D-1}-Ru_D\bigr).
\end{aligned}
\tag{8}
\]

Indeed projection modulo \(U\) maps its kernel to \(\ker T_D\), and every
element of \(\ker T_D\) has unique lifts \(u_i\), since \(R\) is injective.
This gives an isomorphism of kernels. The same entries of the original
matrices recur in the blocks of (8); those repeats are essential.

For generic own factors and common pairs, the other mixed components may
also be treated as independent rational parameters. Consequently (7) or (8)
is an exact criterion for the existence of a generic joint witness, not a
criterion restricted to independently moving target planes.

### The existing \(4+3+2\) stress family

For the already recorded family \(a=9\), even \(m\ge70\), the floor
allocation has one mixed mark and

\[
\delta_4=46,\qquad \delta_3=0,\qquad D=\delta_2=m+22,\qquad L=2m-2.
\]

Fix an actual quadruple component with injective image \(U\). Then

\[
\dim Q=L-46=2m-48,\qquad
\dim Q-D=m-70\ge0.
\]

Although neither image family dominates its full Grassmannian with common
long factors fixed, the desired relative rank is precisely full column rank
of (7) for these **actual** matrices. The upper bound on a polynomial
failure certificate is \(D-1=m+21\).

This identifies a definite missing theorem: prove the actual generic
injectivity of (7), or equivalently prove (4) is nonzero. No such uniform
nonvanishing is proved here. The \(a=9\) original family already has prior
all-width results; this reformulation does not create new case coverage.

### Why a bounded-degree search needs an additional geometric theorem

The degree \(D-1\) in Proposition 2 cannot be replaced by an absolute
constant from pencil size and individual injectivity alone. For arbitrary
\(D\), put \(H=\mathbb C^{D+1}\) with basis
\(u,e_0,\ldots,e_{D-1}\), \(U=\langle u\rangle\), and define

\[
M(\lambda)v=v_{D-1}u+
\sum_{j=0}^{D-2}(v_j-\lambda v_{j+1})e_j.
\]

This is injective at every finite \(\lambda\): the \(u\) coordinate first
gives \(v_{D-1}=0\), and the recurrence gives every other coordinate zero.
The inclusion \(U\hookrightarrow H\) is also injective, and the combined
domain has dimension \(D+1=\dim H\). Nevertheless, their images meet in
\(U\), because

\[
M(\lambda)(\lambda^{D-1},\lambda^{D-2},\ldots,1)=u.
\]

Modulo \(U\), every polynomial kernel vector is a polynomial multiple of
the displayed vector. Its smallest possible degree is therefore \(D-1\).
Tests truncated at degree \(D-2\) would incorrectly certify absence of a
polynomial kernel. The example is an abstract matrix pencil, not a claim
that these spaces are realized by the full Friedland marked constraints.
It proves that a uniform shorter truncation must use additional properties
of those actual constraints. The negative controls in the verifier test
exactly this recurrence and its shortest degree.

## 4. Why a tempting bilinear-transfer argument cannot work

The previous bilinear-nonannihilation-gale proof uses a strong condition:
for every nonzero source residual \(F\) and nonzero receiver covector
\(\lambda\), some independently variable scalar coefficient has a nonzero
bilinear pairing. A maximum-rank derivative argument then excludes a
nonzero right kernel and left kernel simultaneously.

For the actual mixed map of one group, the analogous bilinear map is

\[
\beta_G:W_G\times H_j^*\longrightarrow A_G^*,\qquad
\beta_G(F,\lambda)(v)=\lambda(M_{j,G}(v)F).
\tag{9}
\]

**Proposition 3.** If \(W_G\ne0\) and \(L>d_G\), it is impossible to have

\[
\beta_G(F,\lambda)\ne0
\quad\text{for every }F\ne0,\lambda\ne0.
\tag{10}
\]

**Proof.** Fix any nonzero \(F\). The span of all \(M_{j,G}(v)F\), as
\(v\) ranges over \(A_G\), has dimension at most \(d_G\), because the map is
linear in \(v\). Since \(L>d_G\), that span has a nonzero annihilator
\(\lambda\in H_j^*\). For this pair, \(\beta_G(F,\lambda)=0\). \(\square\)

This obstruction holds for every actual pair tuple and every local
conormal; no genericity assumption is involved. In particular the naive
transfer fails for pair, triple and quadruple groups when \(2m-2>d_G\).

More generally, if a bilinear map
\(R\times\Lambda\to\mathbb C^d\), with
\(\dim R=u>0\), \(\dim\Lambda=v>0\), has no nonzero zero pair, then

\[
d\ge u+v-1.
\tag{11}
\]

Indeed the \(d\) scalar bilinear equations define hyperplane sections of the
Segre variety \(\mathbf P(R)\times\mathbf P(\Lambda)\), whose dimension is
\(u+v-2\). A linear subspace of codimension at most this dimension meets the
Segre variety over \(\mathbb C\), by the projective dimension theorem.
Thus an empty zero locus requires at least \(u+v-1\) equations.

One can apply the first, elementary argument even to the combined
first-factor variations of every group at a fixed mixed mark: for any fixed
global residual tuple their span in \(H_j\) has dimension at most
\(\sum_Gd_G=a\). In the sorted square range \(m\ge a\ge3\),

\[
L=2m-2>a.
\]

Thus universal nonannihilation on the entire ambient left space cannot be
obtained by those variations alone.

### What this obstruction does and does not say

At a maximum-rank parameter, derivatives are paired only with the
**actual right and left kernels**, which may be much smaller and correlated
with the current matrices. Proposition 3 does not produce a left-kernel
vector for the joint map. Its annihilating covector may be unrelated to the
joint cokernel. Therefore it does not prove rank defect, even at a single
actual configuration.

The prior Gale proof remains valid: it uses specially reduced source and
receiver spaces and many genuinely independent coefficients. It never
asserts (10) for the present entire \(W_G\) and \(H_j^*\). A valid mixed-arm
proof may use a kernel-restricted incidence argument, variations of common
long factors, higher-order perturbations, or the exact criteria above.

## 5. Verification and remaining scope

The script verify_mixed_audit.py reconstructs local conormals directly from
literal rank-one equations for the dependent-column configuration

\[
(a,b,c;r)=(9,14,14;51),\qquad
(t_4,t_3,t_2)=(22,17,11),
\]

with one common mixed mark. Both the quadruple and triple own marked long
columns are dependent. It checks local dimensions \((8,0,4)\), checks the
actual joint map, and checks the block map (8) using the same matrices. The
fixture checks the formulation and coefficient ordering; it is not an
extrapolation to arbitrary \(m\), and it adds no new original case.

The independent chart audit and two-prime targeted chart replays are in
CHART_AUDIT.md. The prior rank-one-generated jet/Rado criterion was also
read; its hypothesis does not say these arbitrary mixed pencil coefficient
matrices are rank-one generated. No such hypothesis is asserted here.

The proved statements here are the exact relative criteria, the bounded
polynomial failure certificate, and the impossibility of the strong
whole-space bilinear transfer. **General actual mixed-arm injectivity
remains open.** These statements are rigorous reformulations or proof-method
barriers, not new Friedland coverage or a counterexample.

## Pinned dependencies

- projective-pencil-image/PROOF.md, blob
  d8ea3d9e3520728d19a7d918fc0fb453c2615ded, audited separately.
- bilinear-nonannihilation-gale/PROOF.md, blob
  da3263ebac48254b12412a25f8be4970da6c0982, source and exact scope of the
  strong condition compared in Section 4.
- dual-jet-matroid/PROOF.md, blob
  ffc4e4bcfa0924d3482922cb85c7faf28b33f180, prior rank-one jet criterion.
- uniform-satellite-overmark/MIXED_NEXT.md, blob
  f5c4918d870163de000d5b57ccc5bfca8cc4dec8, actual mixed map and promotion.
- quadruple-satellite-merging/PROOF.md, blob
  25a939eca6d6d8f61020276bed7ea2bb128b4ba1, exact local quadruple rank and
  the \(4+3+2\) allocation.
- The preceding fixed-common-pair dominance obstruction is retained,
  without modification, as a source copy with its parent publication and
  local hash in the provenance manifest.
<!-- END COMPONENT: mixed/ACTUAL_MIXED_RELATIVE_POSITION.md -->

---

## Component 9: mixed/CHART_AUDIT.md

SHA256 `a6df8a1489c40b86888a33022e858d18a4a19244ccf70898014350f1d94fc75d`.

<!-- BEGIN COMPONENT: mixed/CHART_AUDIT.md -->
# Independent audit of the projective-pencil chart

2026-12-08 JST. Source inspected at repository commit
`042f31c8f89d9b3c4906a3b42063079875451b36`. This is a mathematical and
implementation audit. It does not assert a new solution of the assigned
Friedland parent, which remains open. Exact source copies and their blob and
SHA256 digests are recorded in `SOURCE_PROVENANCE.json`.

## Result and quantifiers

Let \(A,B\) be complex vector spaces with dimensions \(d,k+w\), where

\[
k\ge1,\quad w\ge2,\quad 0<q<d,\quad p=d-q,\quad t=dw-q.
\]

Fix generic actual pairs \((x_i,y_i)\), \(1\le i\le t\), and a generic
evaluation vector \(y_*\). Write \(P=\langle x_i\otimes y_i\rangle\).
On its constant-rank open domain the rational map is

\[
\Psi:\operatorname{Gr}(k,B)\dashrightarrow\operatorname{Gr}(q,A^*),
\qquad
Y\longmapsto\operatorname{ev}_{y_*}(P+A\otimes Y)^\perp.
\]

The new source proves the following **image dimensions for fixed generic
pairs**, rather than only a numerical source/target dimension comparison:

\[
\dim\overline{\operatorname{im}\Psi}
\le\min\{kw,qp,(t-w)(w-1)\};
\]

\[
q=1:\quad \dim\overline{\operatorname{im}\Psi}=\min\{kw,d-1\};
\]

\[
w=2:\quad \dim\overline{\operatorname{im}\Psi}
=\min\{2k,qp,q+2p-2\}.
\]

In particular the width-two chart is dominant precisely when

\[
2k\ge qp\quad\text{and}\quad(p=1\text{ or }q\le2).
\]

I found no gap in the proof of these statements. The following checks identify
the parts on which this conclusion depends.

## Projective upper bound

After quotienting by \(Y\), the \(t\) actual second factors and the evaluation
factor yield \(t+1\) projective points of \(\mathbf P^{w-1}\). Their common
projective coordinate change and their independent rescalings do not alter
the evaluation subspace in \(A^*\). A projective frame uses \(w+1\) points;
the remaining \(t-w\) points have \((t-w)(w-1)\) parameters. The source uses
this only on the generic frame open, which is enough for an image-dimension
bound. The independent bounds \(kw\) and \(qp\) are the dimensions of source
and target. For \(w=2\),

\[
(t-w)(w-1)=q+2p-2,\qquad
qp-(q+2p-2)=(p-1)(q-2).
\]

Thus the obstruction at \(q\ge3,p\ge2\) persists even when the parameter
count \(2k\ge qp\) passes. For example \(d=5,q=3,k=3,w=2\) has image
dimension \(5\), although both Grassmannians have dimension \(6\).

## Differential from actual rank-one equations

Take \(B=Y_0\oplus W\), with \(f_0=y_*\), and a rank-one basis

\[
M_i=x_i\otimes v_i
\]

of the projected codimension-\(q\) space. Lift \(v_i\) by an actual vector
\(a_i\in Y_0\). In the graph chart \(Y=\operatorname{graph}(\epsilon S)\),
the projection is \(v_i-\epsilon Sa_i\). If \(F_\alpha\) is a normalized
annihilator basis, differentiating gives

\[
F'_\alpha(x_i,v_i)=F_\alpha(x_i,Sa_i).
\]

Let \(K_j\) be a basis of the common evaluation kernel in \(A\), and write

\[
K_j\otimes f_0=\sum_i c_{ij}M_i.
\]

The differential coordinate \((\alpha,j)\), up to invertible target chart
coordinates, is therefore

\[
\sum_i c_{ij}F_\alpha(x_i,Sa_i).
\]

This calculation uses the actual equations. It does not replace their entries
by independent parameters. A nonzero differential minor at one actual tuple,
together with the required pivot minors, is a nonzero rational-polynomial
condition on the pair tuple and \(y_*\). Hence it yields the stated generic
fixed-pair conclusion in characteristic zero.

## Attainment in the two exact regimes

For \(q=1\), the retained coordinate products and the replacements

\[
R_i=(e_i+e_0)\otimes(f_{j(i)}-f_0)
\]

are in the claimed annihilator and have distinct selected-cell pivots.
For each special last index of a group, the additional replacement obeys

\[
e_i\otimes f_0
=\frac{(e_i-e_0)\otimes(f_1+f_0)-R_i}{2}+e_0\otimes f_1.
\]

Consequently one common lift direction gives the \(w\) independent linear
forms

\[
f_1^*,\ldots,f_{w-1}^*,\frac{f_1^*-f_0^*}{2}.
\]

Using at most \(k\) such lift directions, and zero lifts on unused roots,
proves rank \(\min(kw,d-1)\), including the nondominant range.

For \(w=2\), each chain has \(L+2\) independent actual products
\(x(z)\otimes(f_0+zf_1)\). Expanding in powers of \(z\) gives disjoint
coefficient supports and a Vandermonde matrix. The differential has the form

\[
\sum_i B_i\bigl((Sa_i)_1-z_i(Sa_i)_0\bigr),
\qquad B_i=U_i c_i.
\]

For \(p=1\), the \(B_i\) span a \(q\)-dimensional space. For
\(q,p\ge2\), the two chains of lengths \(q-1\) and \(1\) give \(q\)
independent diagonal directions. Mixing at two common nonzero nodes in
opposite directions adds two independent off-diagonal directions. At the
first common node the mixed product has a nonzero first-root coefficient and
a second-chain component; at the other the roles are reversed. Thus these
two directions remain independent after quotienting by the diagonal ones.
Each extra constant root contributes two more independent directions,
supported in a new root column, while projection to the old root columns
preserves the old rank. The total is \(q+2p-2\).

The coincident nodes at this construction do not cause a gap: the basis
determinant and the selected \(B_i\)-minor are nonzero there. Allowing each
node to vary inside its prescribed chain combination preserves annihilation.
The resulting nonempty open intersects the distinct-node open. Pairing
independent \(B_i\)'s with distinct nodes and assigning a common lift to each
pair makes their two scalar forms independent. This gives exactly
\(\min(2k,qp,q+2p-2)\).

## Comparison with previous results

The previous dense-normal chart, blob
`25bf7a18662723ce68217d404f7cb1deaf2a7561`, assumed

\[
w-1\ge q,\qquad k(w-1)\ge q(d-q).
\]

Its selected-cell construction and Vandermonde differential are valid; the
new exact formulas strengthen the chart statement in the regimes above.
For \(w=2,q=1\), for example, the old sufficient gate was \(k\ge d-1\),
whereas the exact gate is \(2k\ge d-1\). For \(w=2,q=2\), the previous
dense gate cannot apply at all, while the new gate can.

Neither result supplies a bridge to dependent marked long columns. Their
composition still requires a marked-only floor/ceiling theorem and an
independent marked-column decomposition, in particular \(c\ge t\).

The hyperplane endpoint \(h=d-1\) is **already covered without these chart
gates** by `normal-restriction`, Theorem 3, blob
`23e1d2b01cc3d0f77e35ac6c940292ed0c7a555d`. Under the dictionary
\((a_0,b_0,t_0;p_0,q_0)=(b,c,d;t,E)\), it gives

\[
t=(b-2)(d-1)+1,\qquad c\ge t,
\]

\[
f_d(b,c,t,E)=
\bigl[t(d-1)+(2d+b-3)(c-t)-dE\bigr]_+
\]

for every \(E\ge0\). Its actual hyperplane evaluation and incomplete equality
group argument already control the remainder relative to the free-column
image. The endpoint is not additional coverage of the new chart theorem.

## Implementation audit and deliberately limited replay

In the new verifier, the derivative right-hand side columns are ordered by
\((\alpha,\text{quotient coordinate},\text{lift coordinate})\). The
`reshape(d,w,q,w,k)` matches that order. Contracting the first-factor
coordinate with the evaluation-kernel basis gives the correct target chart.
The code independently reconstructs \(K_j\otimes f_0\) in the rank-one basis
and checks the two differential matrices entry by entry before taking rank.
The \(q=1\) subcritical case first constructs enough lift slots and then
truncates them; it does not index nonexistent slots.

`verify_mixed_audit.py` replays seven targeted chart cases at each of two
primes. These include subcritical \(q=1,w>2\), a single chain, two chains,
and the nondominant \(d=5,q=3,k=3,w=2\) example. It also checks one literal
dependent-column \(4+3+2\) configuration and a relative-pencil coefficient
criterion described separately. The resulting JSON distinguishes these
checks. The source's entire earlier verification suite was **not** rerun,
and its historical counts are not added to this audit's executed counts.

## Scope

The exact chart theorem is validated as an auxiliary statement. Exact image
dimension for \(w\ge3,q\ge2\) is not established. General dependent-column
mixed-arm transversality is not established. No literature-priority claim,
archive-wide independent reproof, original generic-rank coverage increment,
Lean geometry verification, or official acceptance is asserted.
<!-- END COMPONENT: mixed/CHART_AUDIT.md -->
<!-- END COMPONENT: baseline/PROOF.md -->

<!-- END ROUND4 COMPONENT: baseline/PROOF.md -->

