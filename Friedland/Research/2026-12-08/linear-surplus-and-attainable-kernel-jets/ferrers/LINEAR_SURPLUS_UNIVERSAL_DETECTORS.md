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
