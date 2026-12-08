# Exact critical tail from the paired nu3 input theorem

2026-12-08 JST. This note derives the arithmetic and original-factor
conclusion from the paired detector theorem in `nu3/`. Both that theorem
and this exact-tail deduction have completed independent paper review,
recorded in `INDEPENDENT_MATHEMATICAL_AUDIT.md`. No new geometric Lean
verification or complete solution of the assigned parent is asserted.

## 1. Precise geometric input and target

Let a=2s+1 be odd, a>=257, and let h=s+1. The new input is:

> For every positive gamma congruent to a modulo four with
> 9 gamma <= 5a-128, every gamma-dimensional subspace of the entire
> actual core conormal at some fixed constructed mixed tuple admits an
> actual width-two head whose residual map is injective on that subspace.

For gamma<=(a-7)/2 this is the inherited full-nu3 construction. The new
paired construction handles the larger remainders. The fixed tuple may
depend on gamma; the argument only requires the corresponding nonempty
unrestricted-core open for the current gamma.

All factors in the raw equations are shared literally, including the
mixed core-tail corrections. A fixed number 3a of homogeneous strip
columns and 4k=3a+gamma mixed rows is used. The property then transfers
to a nonempty open of unrestricted mixed tuples by the previously proved
proper relative-Grassmannian argument. The head may depend on the input
subspace; a single head that works for all subspaces is not assumed.

For a,m,r write Spans(a,m,r) for existence of r fixed triples over C
whose three original tangent arms span C^a tensor C^m tensor C^m.
Set

\[
 R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
 \qquad C=a(a-2)^2,
 \qquad K_3=\left\lfloor\frac{8a-32}{9}\right\rfloor,
 \qquad G_3=4K_3-3a.
\]

Then G_3 is the largest integer congruent to a modulo four satisfying
9G_3<=5a-128. It is positive for a>=257. For positive admissible g put

\[
 Z_3(g)=ah^2-\frac{3a+g}{4}(2a-1),\qquad
 \Theta(g)=\frac{C}{2g}-\frac{a-2}{2},\qquad
 M_3(g)=h+2\left\lceil\frac{Z_3(g)}g\right\rceil.
\]

The new opposite-parity conclusion is

\[
 m\ge M_3(G_3),\quad m\equiv h\pmod2
 \quad\Longrightarrow\quad
 \operatorname{Spans}(a,m,R_a(m)).                 \tag{1}
\]

This uses the exact critical number of points at each width, including
every ceiling carry.

## 2. Every ceiling carry is covered

For a width in (1), write

\[
 q=(m-h)/2,\quad r=R_a(m),\quad k=r-aq,\quad
 \gamma=4k-3a,\quad D=a+2m-2,\quad \sigma=rD-am^2.
\]

Direct polynomial expansion gives

\[
 0\le\sigma<D,\qquad
 \gamma D=C+4\sigma,\qquad
 q\gamma-Z_3(\gamma)=\sigma,\qquad
 4Z_3(g)=C-g(2a-1).                               \tag{2}
\]

Thus gamma is precisely the smallest integer of residue a modulo four
that is at least C/D. It is positive. Also M_3(g) is precisely the least
integer of parity h that is at least Theta(g). Consequently
m>=M_3(G_3) implies 0<gamma<=G_3, so the new detector applies at the
current critical remainder. Changing the remainder means choosing its
corresponding proved detector; no excess points are removed.

The unrestricted expected-core lemma applies: k=(3a+gamma)/4<=K_3<a
and k-1< a <= s^2=(h-1)^2 for a>=257. Its core conormal dimension is
Z_3(gamma). This dimension is greater than gamma: since k<a,

\[
 Z_3(\gamma)>a(h^2-2a+1)=a(s^2-2s)>a>\gamma.
\]

Thus every smaller subspace extends to a gamma-plane. Intersect the
universal-detection and expected-core-rank opens. On one common mixed
tuple, q successive actual width-two heads remove min(gamma,current
dimension) each. Equation (2) says q gamma>=Z_3(gamma). The residual
core conormal is zero, and the inherited cross-head reconstruction opens
can be imposed simultaneously. This proves (1) at exactly r points.

The positivity of q and the condition m>=a also follow from the stated
threshold. Indeed G_3<a, so Theta(G_3)>(a-2)(a-3)/2>a for a>=257.

## 3. Both parities and an explicit uniform bound

Retain the already proved nu1 theorem with

\[
 G_1=4\lfloor2a/5\rfloor-a,\quad
 Z_1(g)=as^2-\frac{a+g}{4}(2a-3),\quad
 M_1(g)=s+2\left\lceil Z_1(g)/g\right\rceil.
\]

It covers all m>=M_1(G_1) of parity s for every odd a>=97. Combining
it with (1) yields the **both-parity** threshold

\[
 T(a)=\max\{M_1(G_1),M_3(G_3)\},\qquad
 m\ge T(a)\ \Longrightarrow\ \operatorname{Spans}(a,m,R_a(m)). \tag{3}
\]

Since G_1=3a/5+O(1) and G_3=5a/9+O(1),

\[
 M_1(G_1)=\frac56a^2+O(a),\qquad
 M_3(G_3)=\frac9{10}a^2+O(a),\qquad
 \boxed{T(a)=\frac9{10}a^2+O(a)}.                   \tag{4}
\]

Here is a sufficient bound without asymptotic notation. Since
G_3>(5a-164)/9>0 and parity rounding adds less than two,

\[
 M_3(G_3)<\frac{9a(a-2)^2}{10a-328}-\frac{a-2}{2}+2.
\]

Exact polynomial division gives

\[
 \frac{9a(a-2)^2}{10a-328}-\frac{a-2}{2}
 =\frac9{10}a^2+\frac{1271}{50}a+\frac{106847}{125}
   +\frac{17502408}{125(5a-164)}.
\]

For a>=257 the last term is less than 125. Therefore

\[
 M_3(G_3)<\frac9{10}a^2+\frac{1271}{50}a+982.
\]

The existing bound
M_1(G_1)<=ceil(5a^2/6+11a/18+13) is smaller. Hence a convenient
explicit consequence of (3) is

\[
 \boxed{m\ge\left\lceil
       \frac9{10}a^2+\frac{1271}{50}a+982
       \right\rceil.}                             \tag{5}
\]

The exact formula T(a) is preferable for concrete dimensions; (5) is a
uniform sufficient estimate.

All inherited coverage is retained. If T_old(a) is the previously proved
both-parity threshold, the combined sufficient threshold is
min(T_old(a),T(a)); the earlier one-parity tail and its explicit
opposite-parity bands remain available as well. The leading coefficient
improves from one to nine tenths, but the new sufficient threshold need
not be smaller at every finite a. For example, at a=257 the old
both-parity threshold is 65666, whereas T(257)=66719. The source-specific
comparison and further exact examples are in `HISTORY_AND_SCOPE.md`.

## 4. Original integer-grid quantifiers

Put N=am^2. Spanning at r=R_a(m) gives a nonzero N-square minor of the
original three-arm tangent matrix. Each entry is a product of two actual
factor coordinates. This one minor has degree at most 2N in each
coordinate, so successive univariate root bounds give a nonzero value
on {0,...,2N} in every coordinate. Consequently the fixed arrays belong
to Fin(2N+1), with exactly R_a(m) points, **before** the universal
quantifier over the target complex tensor. All three tangent arms are
preserved. The grid bound is taken from one original minor, not a product
of auxiliary construction minors.

This is the original assigned-parent interface. It does not assert that
every tensor has rank at most the generic rank; the tangent spanning
identity and the generic-rank conclusion have their usual distinct
quantifiers.

## 5. Sources and scope

The exact nu1 tail and unrestricted-core arguments are retained at commit
`1096ebd664365e0c77b14f076aded0253c16a6c5` under
`Friedland/Research/2026-12-08/linear-surplus-and-attainable-kernel-jets/`,
respectively `root/LINEAR_CRITICAL_TAIL.md` and
`ferrers/sources/OPENNESS_TRANSFER.md`. The new nu3 theorem must be read
with its actual-factor proof and independent review in this continuation.

The assigned parent still includes widths a<=m<T(a) for unbounded odd a.
Those are not resolved by this tail theorem. Finite exact arithmetic
checks in `check_both_parity_tail.py` are controls of (2), thresholds and
rounding; they do not replace the all-dimensional geometric proof.
