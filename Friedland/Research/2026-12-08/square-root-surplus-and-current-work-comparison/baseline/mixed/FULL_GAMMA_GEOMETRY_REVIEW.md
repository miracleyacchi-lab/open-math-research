# Independent review of full residual star-core detection

2026-12-08 JST. Review by the mixed-map audit agent, independent of the
geometry author and the parent's review. I read the full two manuscripts,
with a detailed challenge of Sections 3–6 of FULL_GAMMA_STAR_CORE.md and
the actual high-moment calculation. The exact texts are preserved in the
sources directory.

| Reviewed text | SHA256 |
|---|---|
| FULL_GAMMA_STAR_CORE.md | aaeea0cad1c4871ec6e02a237e071fd2f7d9b9036affba6f099c6036a4ede286 |
| HIGHER_OVERFLOW_FORMULA.md | 9998dc413006487d662975a2415601de8f89fab796890e90b27b28eacb03c5c6 |

**Verdict:** PASS for the stated range \(a=2s+1\ge49\) and the specified
\(k,\gamma\), using the pinned actual radial, ordinary detector and
cross-head dependencies. No correction is requested. This is a mathematical
review; the author's numerical controls were not replayed by this reviewer.

## 1. Invariant-plane classification includes the missing star directions

Write \(s=4u+j\), so
\[
a=8u+2j+1,\quad k=3u+j,\quad
\gamma=4u+2j-1,\quad \delta=a-k=5u+j+1.
\]
Therefore
\[
\delta-\gamma=u-j+2>0
\]
for \(u\ge6\). If an invariant \(\gamma\)-plane contains \(F\) with
nonzero contraction on some marked first vector, the first-factor shears
produce \(\delta\) independent tensors in the first annihilator. The
original \(F\), which does not annihilate that marked first space, is
independent of them. The contradiction uses \(\delta+1>\gamma\), not an
unsupported confinement of the long factors.

After this first confinement, the full core conormal consists exactly of
the tensors in the first annihilator with no star-star component. The
product torus has distinct weights on its coordinate tensors, and
triangular/shear invariance gives lower ideals with the star index last
in each long chain.

A B-star cell with a positive first or C index forces at least \(2s\)
cells. Since \(\gamma\le s+2<2s\), its first and C indices must both be
zero. Its downward closure is one complete stripe of \(s\) cells.
There cannot be another B-star cell. A C-star cell cannot coexist, since
the two stripes would have \(2s-1>\gamma\) cells. Thus the only additional
type has one full stripe and \(j-1\le2\) ordinary cells. When \(j=0\),
this type is impossible. The classification is exhaustive in the stated
range.

The bad locus is closed in a projective Grassmannian and invariant under
the actual-factor action of the smooth connected solvable group fixing
the mixed tuple. I independently located Corollary 17.3 on printed page
353 of [Milne's corrected text](https://www.jmilne.org/math/Books/iAG2022.pdf).
Its hypotheses match this setting, so a nonempty bad locus would contain
a fixed plane of one of the classified types.

## 2. Higher overflow is computed for the actual functional

The moment recurrence
\[
m_{a+n}=m_n-m_{n+1}
\]
follows because the actual functional acts on evaluations at roots of
\(Q_a(T)=T^a+T-1\). The first exceptional moment
\[
m_{a-1}=-1-\mathbf1_{s\text{ even}}t^{a-1}
\]
is used before the recurrence. Thus the formal high moments are never
substituted for actual remainder values.

For product degree \(N=a+r\), the coefficient sequence in
\(D_tX^pD_tX^L\) is on its decreasing part at all \(d\ge a-1\), with
coefficient \(N-d+1\). Its formal high contribution is
\[
(-1)^{s-1}\left\lceil\frac{r+2}{2}\right\rceil t^N.
\]
The actual contribution of the exceptional moment and the next two
moments simplifies to
\[
\bigl(1-\mathbf1_{s\text{ even}}(r+2)\bigr)t^N,
\]
using \(t^a=1-t\). Their difference gives the claimed positive coefficient
\[
\lfloor s/2\rfloor-\lfloor b/2\rfloor
\]
for \(N\ge a\). This includes \(r=0\).

At \(N=a-1\), the response retains its constant term \(-1\) even when
the high coefficient vanishes. Below that degree the coefficient is
positive for \(L\ge4\); at \(L=3\) it is positive precisely for odd
B-offset. These distinctions are correctly respected by the later
projection assignment.

The root assertions also hold: zero is not a root, a repeated root would
force \(t=a/(a-1)>0\) together with
\(at^{a-1}+1=0\), and opposite roots are excluded by
\(Q_a(t)+Q_a(-t)=-2\). Therefore the nodes and their squares have the
distinctness properties used in the incidence bounds.

## 3. Ferrers projection assignment uses valid actual tail slots

For a reserved-only projection \(J\), write \(n=|J|\) and let \(w\) be
its first row length after the allowed transpose. If
\(n=\rho+t\), \(1\le t\le3\), at least one of row length or row count is
at least \(t+1\): otherwise \(n\le t^2\), impossible for \(s\ge24\).
This yields \(w\ge n-\rho+1\).

The assigned B offsets
\[
b_0=0,\qquad b_i=\sum_{v=1}^i\lambda_v
\]
have maximum \(n-w\le\rho-1\), and the C offsets
\[
z_l=\rho-1-l
\]
also lie in the available list. The intervals in successive rows concatenate:
their sums are exactly
\[
[\rho-w,\rho-w+n-1].
\]
Thus the product degrees are consecutive and include \(a-1\).

If \(w=\rho\), the shift of every B offset by one is valid:
the largest shifted value is at most \(4\le\rho-1\). The only chosen
\(L=3\) cell lies in the first row and now has B-offset \(1\), so its
otherwise possible zero coefficient is avoided. The other cells have
\(L\ge4\). There is no invocation of nonexistent long reserve slots.

After multiplying responses by \(T^3\) and reducing by \(Q_a\), the
high monomials, the special \(dT^{a-1}-1\), and the low
\(T^r(1-T)\) terms are independent. If \(d=0\), the constant survives
and is independent of polynomials divisible by \(1-T\); after high
degrees are eliminated this proves the same conclusion. The support
intervals give a gap of length exactly
\[
g=a-n-1
\]
within the coefficient degrees \(1,\ldots,a-1\). This formula also
covers an interval ending at \(a-1\), where the low part is just the
constant.

## 4. Extra first levels are added with shared covectors

For \(d\ge1\), the coefficient of \(T^d\) in
\(Q_a(T)/(T-t_i)\) is \(t_i^{a-1-d}\). Thus a gap of \(g\) consecutive
coefficients gives \(g\) consecutive Vandermonde equations in the
nonzero node values. Any vector supported on at most \(g\) nodes must
vanish. The response space therefore has minimum node support at least
\(a-n\), and multiplying by \(T^3\) does not change support.

Let \(E=\gamma-n\le4\). Since \(a-n>E\), deletion of at most \(E\)
nodes does not lower the rank of any level response subspace. The
successively chosen disjoint sets \(S_i\) with invertible restrictions
therefore exist. With indicator covectors on these sets, a relation in
the proposed direct sum first vanishes outside their union, forcing the
level-zero term to be zero. Restriction to each \(S_i\) then kills the
other terms. This proves the full \(\gamma\)-column independence open.

The transversal \(U\)-conditions are compatible with this open:
\(\alpha_i=T^{3i}\) makes the exponents of \(U,DU,D^2U\) distinct and
less than \(a\) for \(\ell\le5\). Both nonempty opens occur in the same
irreducible space of covectors. In the star-stripe case both can likewise
be taken with \(\alpha_0=\mathbf1\) fixed.

For projections below the cutoff, I checked the cited ordinary construction
directly. Its scalar inequality is \(b+L=4+d\le n+3\le s\), so its actual
degree requirement depends on \(n\), not on the total \(\gamma\).
The long slots used by the projection fit the available \(\rho\) slots.
The first covectors can still be completed because \(a-k\ge\gamma\).
This justifies the claimed extension of the construction's use beyond
the older theorem's convenient \(\gamma\le s-3\) formulation.

## 5. Incidence dimensions for the whole reserved-only plane

The four vectors modulo \(U\) are
\[
D^3v,\quad D^4v,\quad w,\quad D^2w,\qquad w=v+P.
\]
Rank \(r\) imposes exactly \(kr\) independent conditions on the \(k\)
ordered rows of \(X\in(U^\perp)^k\).

For rank at most three, a relation is parameterized by \(\mathbf P^3\).
Its diagonal polynomial has at most four node zeros, hence solution
fiber dimension at most four. The remaining parameters have dimensions
\(\gamma\) for \(P\) and \(\ell\) for the vector in \(U\). Projectivizing
gives the bound \(\gamma+\ell+6\).

For rank at most one, the first pair has affine solution dimension at
most \(\ell+2\): one projective relation, \(\ell\) coordinates in \(U\),
and at most one node root. The same count holds for the second pair
because node squares are distinct. Ignoring \(w-v\in F\) enlarges the
family, so its projective dimension is at most \(2\ell+3\).

Rank zero is excluded exactly by \(U\cap DU=0\) and
\(U\cap D^2U=0\). The numerical inequalities are uniform:
\[
4k=a+\gamma,\quad 2k-\gamma=2u+1\ge13,\quad
k\ge18,\quad\ell\le5.
\]
Hence the rank-four dimension is \(4k-1<4k\); the rank-two/three
bound is at most \(\gamma+11<2k\); and the rank-one bound is at most
\(13<k\). Every stratum is too small to dominate the \(X\)-space.
This proof is uniform in the unbounded dimension parameter; it does not
infer the infinite range from finite sampling.

## 6. The star stripe retains the actual cancellation

The B-star response is
\[
(0,0,-XD^{L-2}\alpha,0)^T,
\]
because its fourth-row radial term cancels the actual core-tail term.
For \(L=4\), the stripe therefore contributes the \(-\lambda D^2\mathbf1\)
term only in the third vector. This cancellation was checked against the
literal mixed-head equations; the column is not incorrectly treated as
an ordinary reserved-reserved response.

The descending B powers and successive C powers give degrees
\(s+3,\ldots,a+e\), with \(e\le2\). All powers lie in the actual tail lists.
The ordinary columns have dimension \(\gamma-1\), and their first-level
count is at most three. The extra open condition
\[
U\oplus D^2U\oplus\langle D^4\mathbf1\rangle
\quad\text{direct}
\]
is nonempty, using the exponents \(0,3,6\), their shifts by two, and \(4\).

The rank-two/three count is unchanged after replacing one response
parameter by \(\lambda\). The last pair now has affine solution dimension
at most \(\ell+3\), so the projective rank-one bound is
\(2\ell+4\le10<k\). At rank zero, \(v=0\); applying \(D^2\) to
\(P-\lambda D^2\mathbf1\in U\) and using the direct sum above forces
\(P=\lambda=0\). Thus all strata are excluded. Swapping the actual
B and C factors gives the C-star case with all corrections preserved.

## 7. Common tuple, deformation, and limits

The full square augmented matrix forces \(\operatorname{rank}X=k\),
since its rank is at most \(4\operatorname{rank}X\). A change of first
basis can simultaneously transport this ordered independent mixed tuple
to a fixed tuple and its selected annihilator covectors to the designated
coordinate covectors. This is possible because the two lists have zero
pairings and can be extended to dual bases. It transports actual pure
factors as well. Thus the Borel exclusion really occurs at one common
mixed tuple.

The deformation and stacking steps agree with the independently reviewed
root theorem. Here \(k\le s\), and the displayed lower bound on expected
core dimension is
\[
Z\ge s(2s-1)(s-1)>\gamma,
\]
so there is no small-remainder extension issue. The identity with the
critical count is checked separately in the root review.

The theorem is limited to its specified \(a\ge49\) family. This review
does not extend it to arbitrary critical \(k\), to the other parity of
width, or to \(a<49\). Those ranges require their separately stated
detectors and arithmetic arguments. The original assigned Friedland
parent is not settled by this geometry statement alone.
