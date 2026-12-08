# Hyperplane normal pooling without the divisibility hypothesis

2026-12-08 JST. Paper proof; original assigned square parent remains **OPEN**.
No geometric Lean verification is claimed. The marked-only part below is proved
directly, without using the full F062 batching theorem. The free-column part uses
the actual evaluation-plane dominance lemma from the pinned
`joint-column-rounding/PROOF.md` (blob
`40df6524c244f0edc7a0cbf98016dcb421a5e04a`).

## 1. Statement and exact meaning

Work over the complex numbers. Let

\[
 d\ge2,\quad b\ge3,\quad
 t=(d-1)(b-2)+1,\quad c=t+u\quad(u\ge0).
\]

In particular, \(t\ge d\). Put

\[
 n=db-t=2d+b-3,\qquad k=\lfloor n/d\rfloor,
 \qquad q=n-dk,\qquad w=b-k.
\]

Let \(f_d(b,c,t,E)\) denote the generic conormal dimension of the span of
\(t\) actual full affine Segre tangent spaces in
\(A\otimes B\otimes C\), with dimensions \((d,b,c)\), and \(E\)
additional actual first-only arms \(A\otimes y\otimes z\).

**Theorem.** For every integer \(E\ge0\),

\[
 \boxed{f_d(b,c,t,E)
   =[t(d-1)+nu-dE]_+
   =[dbc-t(d+b+c-2)-dE]_+}
 \tag{1}
\]

holds if any of the following conditions is satisfied:

1. \(u=0\), with no further restriction;
2. \(q=0\), with no further restriction;
3. \(0<q<d\), \(k\ge d-q\), and \(w\ge\max(2,q)\).

For this endpoint, write \(b-3=\ell d+q\). Then
\(k=\ell+2\) and \(w=\ell(d-1)+q+1\), so in the third case the
second gate on \(w\) is automatic and it is enough that
\(\ell+q\ge d-2\).

This is the endpoint \(h=d-1\) of the preceding normal-column setup. It
removes that theorem's requirement \(h\mid d\) at this endpoint. For
\(d\ge3\), \(d-1\nmid d\). The theorem does not remove the hypothesis
\(t\le c\): it does not establish the original square mixed-arm map when
its marked third factors are dependent.

## 2. Initial conormal and a direct single-normal proof

Take generic actual pairs \((x_i,y_i)\in A\times B\), \(1\le i\le t\),
and choose the independent third factors to be the first \(t\) coordinate
vectors of \(C\). Set

\[
 P=\operatorname{span}\{x_i\otimes y_i:1\le i\le t\},
 \qquad L=P^\perp\subset A^*\otimes B^*.
\]

Since \(t<db\), a coordinate-pair witness proves
\(\dim P=t\), hence \(\dim L=n\), on a nonempty open set. A dual
tensor is a list of \(c\) bilinear forms. The full C-arm of every mark
places every form in \(L\). At marked column \(i\), the A- and B-arms
also require

\[
 N_i=L\cap(x_i\otimes B+A\otimes y_i)^\perp.
\]

After these tangent equations, the remaining \(t-1\) radial pairs are
generic rank-one evaluations on a vector space of dimension
\((d-1)(b-1)\). Their generic independence follows by choosing their
projections to be distinct coordinate pairs. Therefore

\[
 \dim N_i=(d-1)(b-1)-(t-1)=d-1.
 \tag{2}
\]

These nonempty opens for all labels coexist on the same irreducible actual
pair parameter space. Thus the initial conormal is exactly

\[
 \bigoplus_{i=1}^t N_i\ \oplus\ L^{\oplus u},
 \qquad D_0=t(d-1)+nu.
 \tag{3}
\]

Fix an additional generic \(y_*\in B\). The evaluation
\(\operatorname{ev}_{y_*}:N_i\to A^*\) is injective. Indeed, a form in
its kernel annihilates both \(y_i\) and \(y_*\) in B and \(x_i\) in A,
so it is a form on dimensions \((d-1,b-2)\). The other

\[
 t-1=(d-1)(b-2)
\]

generic projected radial pairs span that entire tensor product, again by
the coordinate-pair witness. This proves the kernel is zero on a
nonempty open, simultaneously for all \(i\). Every evaluated form
annihilates \(x_i\). By (2), its image is **exactly**

\[
 \operatorname{ev}_{y_*}N_i=x_i^\perp\subset A^*.
 \tag{4}
\]

This equality is the decisive point: the marked images are actual
independently varying hyperplanes, not arbitrary subspaces inferred from
a dimension count or from subset ranks.

## 3. A coordinate incidence lemma for actual common-vector probes

Let \(S_1,\ldots,S_v\subset A^*\) be independently general subspaces
of prescribed dimensions \(s_i\), with \(0\le s_i\le d\). For a
coefficient matrix \(Z=(z_{ji})\), consider

\[
 \Psi_J:\bigoplus_iS_i\longrightarrow(A^*)^{J},
 \quad (v_i)_i\longmapsto\left(\sum_i z_{ji}v_i\right)_{j=1}^J.
\]

For generic subspaces and generic \(Z\), simultaneously for every
prefix \(J\),

\[
 \operatorname{rank}\Psi_J=\min\left(dJ,\sum_i s_i\right).
 \tag{5}
\]

For a witness, allocate to each successive \(S_i\) its \(s_i\)
successive coordinate axes cyclically modulo \(d\), continuing the
cyclic counter from the preceding subspace. No subspace repeats an axis
because \(s_i\le d\). The number of appearances of each coordinate
is either \(\lfloor\sum s_i/d\rfloor\) or its ceiling. Choose distinct
positive \(\lambda_i\) and let \(z_{ji}=\lambda_i^{j-1}\). On each
coordinate the restricted coefficient matrix is Vandermonde, so its
rank is the smaller of \(J\) and the incidence count. Summing these
balanced ranks gives (5). All required rank conditions are nonempty
Zariski-open conditions on the product of Grassmannians and coefficient
space. There are only finitely many prefixes before saturation.

In the marked-only case, (4) means the target product consists of
\(t\) hyperplanes. Since the \(x_i\)'s are independently general,
the actual map to this product is dominant. The nonempty normal-rank
opens and the inverse image of (5) intersect in the actual factor
parameter space. The coordinate hyperplanes need not themselves
satisfy the generic normal equations: they witness a nonempty target
open, which is then pulled back by dominance.

Each row of \(Z\) is precisely one actual first-only probe with B-factor
\(y_*\) and C-factor \(\sum_i z_{ji}e_i\). Thus (3)--(5) prove (1)
for \(u=0\), for every \(E\), including nonsaturated prefixes.

## 4. Pooling the free columns

For each free column \(j\), choose a \(k\)-plane \(Y_j\subset B\)
and first apply \(k\) actual probes with C-factor that coordinate
vector and B-factors a basis of \(Y_j\). The surviving free space is

\[
 H_j=(P+A\otimes Y_j)^\perp,
 \qquad \dim H_j=q.
\]

The generic dimension is obtained from independent projected radial
pairs in \(A\otimes(B/Y_j)\); it imposes exactly \(dk=n-q\)
conditions. Consequently each earlier prefix of these \(k\) probes
also has full possible rank \(d\) per probe. The probes supported in
different free columns do not interact, so the first \(ku\) probes
have rank \(dku\). If \(q=0\), they kill all free columns.

If \(q>0\), invoke the pinned actual evaluation-plane lemma: under
\(k\ge d-q\) and \(w\ge\max(2,q)\), for generic common actual pairs
and \(y_*\), the rational map

\[
 Y_j\longmapsto\operatorname{ev}_{y_*}(H_j)
 \quad\hbox{from }\operatorname{Gr}(k,B)
 \hbox{ to }\operatorname{Gr}(q,A^*)
\]

is dominant, with evaluation injective. Independent variables \(Y_j\)
give product dominance for the SAME fixed generic common pairs and
the SAME \(y_*\). Combining this with the dominant projection to the
independent actual \(x_i\)'s proves that the complete map to the
product of the marked hyperplanes and the free \(q\)-planes is
dominant. More explicitly, a nonempty open of actual pair parameters
projects dominantly to the \(x_i\)-space, and above every generic such
pair tuple the free-plane maps are dominant; hence a nonempty target
open has nonempty inverse image. The finite normal-rank and projection
conditions are all retained.

Apply (5) to the \(t\) hyperplanes and the \(u\) free \(q\)-planes.
The subsequent probes have common B-factor \(y_*\), with their
Vandermonde C-coefficients on all \(t+u\) columns. Every subsequent
prefix has rank

\[
 \min(dJ,t(d-1)+uq).
\]

Together with the initial \(ku\) free probes this is
\(\min(dE,D_0)\) for every total prefix \(E\). The dimension lower
bound for full tangent spaces and first-only arms is exactly the
positive part in (1), so the generic upper bound is equality. Extra
probes after saturation are unrestricted.

## 5. A perfect rectangular corollary with all dimensions unbounded

For every odd integer \(d\ge5\), put

\[
 b=d+1,\quad t=d^2-2d+2,\quad
 g=\frac{3d-1}{2},\quad
 a=gd,\quad
 u=\frac{d-1}{2}t,\quad c=t+u=\frac{d+1}{2}t,\quad r=gt.
\]

The local quantities are \(n=3d-2\), \(k=2\), \(q=d-2\),
\(w=d-1\), so the free-plane gate holds. Moreover,

\[
 t(d-1)+nu=d(g-1)t.
 \tag{6}
\]

Split the a-dimensional factor into \(g\) groups of dimension \(d\)
and assign \(t\) full marks to each. Every group sees
\(E=(g-1)t\) actual external first-only arms from the other groups.
The local projection from the common actual parameter space is
surjective onto the own factors and external pairs of each group.
Thus the nonzero local maximal minors coexist on the same irreducible
parameter space. By (1) and (6), every group has zero conormal, so
the original tangent map is onto. The identity

\[
 abc=r(a+b+c-2)
\]

proves exact generic rank \(r\) by the usual parameter lower bound
and dominance of the sum map. The factors are sorted as \(b\le a\le c\)
and \(c\le(a-1)(b-1)\). For example:

| d | sorted format (b,a,c) | r |
|---:|---:|---:|
| 5 | (6,35,51) | 119 |
| 7 | (8,70,148) | 370 |
| 9 | (10,117,325) | 845 |

These are consequences of the present auxiliary theorem. No claim
is made that they are new relative to the full literature or every
prior construction. The marked-only \(b=3,t=d\) subcase already follows
from the pinned proportional-scaling theorem.

If \(N=abc\), surjectivity supplies a nonzero \(N\)-square minor of
the ORIGINAL tangent matrix, of degree at most \(2N\). The elementary
Cartesian grid lemma gives factor coordinates in \(\{0,\ldots,2N\}\),
fixed before any target tensor is specified. This bound is applied to
the original Jacobian minor, not to a rational normal-space numerator.
It proves a uniform fixed tangent decomposition, not rank at most r
for every tensor.

## 6. What remains missing for the square parent

The square reduction's overmarked triple groups generally have
\(t>c=m\). Their third factors cannot be normalized to independent
coordinate columns, so (3) no longer holds. This theorem proves no
new joint injectivity assertion for those dependent-column groups.
Likewise, knowing only that each \(M_{j,G}\) is injective, or that
every subset of image spaces has the expected sum dimension, does
not justify treating those images as independent generic planes.
The exact equality (4) and the actual conditional dominance in
Section 4 are the reasons the present proof avoids that gap.

The original assigned parent and its geometric Lean formalization
remain OPEN. Finite checks accompanying this proof test literal
actual systems and do not establish its infinite quantifiers.
