# Geometric audit of the stationary input to FORTYEIGHT §§2–3

**Frozen inputs.** 58927f72:FORTYEIGHT.md §§2–3,
e4a9da05:OLD_CODE_GROWTH.md §1, d6821a71:STATIONARY_FOURIER.md
lines 3–110 and LIFTS.md. See PAPER_INPUTS.sha256. The arithmetic
fault and its \(a\ge48\) replacement are in STATIONARY_48_REPLACEMENT.md.
The present audit concerns the path from the coded-arm construction
to the mixed and cut rank inequalities; it is not a replay of the
final interval selectors or a new Lean proof.

## 1. The coded-arm construction

Use the notation \(e,t=qe+s\) of STATIONARY_FOURIER. For \(s=0\),
the coordinate-code groups of \(q\) labels are valid in the single
quotient: fix one group, take its first marks independent, then the
other \(r-q\) radial products independent after projecting by their
span, since \(r-q\le(a-q)b\), a consequence of \(qb\le E\).
This gives a nonempty open for each group on the **same** pairs,
and the finitely many opens meet.

For \(0<s<e\), \(d=\lfloor b(e-s)/e\rfloor\) satisfies
\(1\le d<b\) from \(e\le b\). Each column quotient is by the kernels
specified in the construction; its actual owner marks are included
in a basis of these kernels. In the main five-dimensional space the
two images are compatible on the one identified line:
\(B(0)=-\lambda_j(1,1)\) and \(A(1)=(1-\eta_j)(1,1)\);
scale the second map by \(-\lambda_j/(1-\eta_j)\).
The resulting two main coordinates have rank two, as is seen on
\(B(0),B(\infty)\). In the short-width four-dimensional variant they
also agree on \(B(\infty)=A(0)\), because
\(\eta_j=u_j/(u_j-\lambda_j)\) and
\(-u_j=\lambda_j\eta_j/(1-\eta_j)\).
For fixed nonzero \(u\), choose parameters away from zero, poles and
the finitely many coincidences. In particular at the first \(e\)
columns the ratios \(u_j/\lambda_j\) are distinct: their phases
after removing \(u\) have range of length \(<1\).
At other columns the common dummy \(\lambda_*\) is chosen away from
a finite bad set. The extra conic parameters chosen from the first
\(e\) columns are therefore distinct and avoid \(0,1\).
In either version \(w=A(\infty)\) maps to a nonzero multiple of
the last main coordinate. At columns in the short-width variant
with an ordinary owner, the dummy base vector \(d_0=B(\lambda_*)\)
is killed in both main coordinates. It is independent of \(w\),
so the added functional sending \(d_0\) to 1 and \(w\) to 0 exists.
The ordinary owner is then killed as prescribed, while the other
ordinary labels and the virtual own-column replacements span the
ordinary coordinates. At columns without an ordinary owner, the
ordinary code pivots may have main-coordinate components; this
does not affect independence, since their independent ordinary
coordinates force all those coefficients to vanish in any
relation among objects supported in the main space.

In each column temporarily adjoin the omitted own-label directions
only for the independence test. After the ordinary pivots, the \(e\)
base pivots with the distinct coordinate codes span all main-code
coordinates, because \(1-u_j\xi^\ell\ne0\) by the finite exclusion
on \(u\). Eliminating in the last main coordinate leaves, up to
irrelevant signs and nonzero scalar factors,
\[
 (1-u_jT)^{-1}\varphi_k-w_k\varphi_k,\qquad k\in I,
\]
where \(T\varphi_k=\varphi_{k+1}\).
Dividing by the nonzero column image of \(w\) is permitted here:
it rescales the arbitrary coefficients in each last-coordinate
equation, not the actual added radial list. For the added radials
the residual frequency support is exactly \(D\).
Fourier expansion of the recurrence yields invertible propagation
off sources/sinks. This argument applies at every fixed auxiliary
label and frequency on the permutation cycles
\((k,i)\mapsto(k+1,i+1)\) in \(\mathbb Z/e\times\mathbb Z/b\).

Here is the precise cyclic count. Extend the indicator of \(I\)
periodically to \(\mathbb Z\), using
\(\lfloor(\ell+s)e/s\rfloor=\lfloor\ell e/s\rfloor+e\).
In an integer interval \([J,J+N)\), its visits are counted by integers
\(\ell\in[sJ/e,s(J+N)/e)\), so number at most \(\lceil Ns/e\rceil\).
The same reasoning gives \(\lceil Nd/b\rceil\) for \(D\).
At each site the indicator of source minus sink is the sum of the
two membership indicators minus 1. Since \(s/e+d/b\le1\),
every window has at most one more source than sink, by
\(\lceil x\rceil+\lceil y\rceil\le\lceil x+y\rceil+1\).
Thus between any consecutive source visits there is a sink, also
across the end of the cycle, or between the one source and its
next periodic visit. Invertible propagation back from the sink
kills that source value. If a cycle has no sources but has a sink,
the same propagation kills every value. A cycle with neither has
one nonzero product of propagators proportional to a strictly positive
power of \(u\), so this product is different from 1 for generic \(u\).
In the short-width construction the factors on \(I\) have extra
positive powers of \(u\) since \(w_k/(w_k-1)=u_j/\lambda_j\)
at the assigned column. These are additional finite exclusions.
All values vanish in every case. The recurrence then makes every
coefficient of every residual extra direction vanish, *including*
those tested with virtual own-column copies.

Finally remove all virtual directions. The number of true radial
vectors before pruning is
\((a-q-1)b+d=ab-\lceil tb/e\rceil\ge r\).
Delete only excess nonselected radials and retain the \(t\le r\)
selected labels. A subset of an independent list is independent.
Thus the proof gives a witness for the actual \(t(b-1)\) pure
arm vectors modulo these actual \(r\) radials, not an augmented
model relying on virtual directions.

## 2. One common realization; connection to the first velocity

Let \(Q=(A\otimes B)/\mathcal R\), where
\(\mathcal R=\langle x_i\otimes y_i:1\le i\le r\rangle\), and
\(U_i=\operatorname{im}(x_i\otimes B\to Q)\).
Assign all \(r\) labels among batches within their capacities.
For each batch the previous witness provides a nonzero polynomial
minor on the common pair variables and that batch's code variables.
To write this minor before projection, include all radial copies
with the \(b-1\) selected own-chart pure columns per retained
label. Their independence implies the desired projected rank.
The relevant opens are all in the **same** irreducible product
of pair variables and all batch code variables; hence they meet.
Take the batch codes supported in the corresponding disjoint
third-coordinate summands. On this actual placement,
\[
    \bigoplus_i U_i\longrightarrow Q\otimes C,\qquad
    (s_i)_i\longmapsto \sum_i s_i\otimes z_i
\]
is injective. A literal minor including the full radial copies
then gives a principal open where it is injective on unrestricted
triples. This proves a rank statement for the original shared
marks, not independence of preassigned abstract quotient planes.

If every first projective velocity of a true relation is zero,
normalize the pair velocities by the two scale directions and
project the Jacobian equation modulo \(\mathcal R\otimes C\).
Only the pure second terms remain; their classes are all zero
by the displayed injectivity. The map from the second velocity
space modulo its own marked line to \(U_i\) is injective generically:
project the other \(r-1\) radial products into
\((A/\langle x_i\rangle)\otimes B\), where they are generically
independent since \(E\ge b\) gives \(r\le(a-1)b\).
For each label this has a coordinate-products witness, and the
finitely many opens meet. The affine third velocities then
vanish by independence of the radial products. Thus the whole
normalized relation is zero, not necessarily the original affine
representative before killing the two scales.

A genuine defect of corank \(\nu>0\) has a nonzero normalized
relation, by domain dimension \(r(L+c)\) and nullity
\(\nu+\sigma>0\). The preceding proof gives one first-nonstationary
relation at some label; a nonzero affine first velocity parallel
to \(x_i\) does not count. The actual contact containment in LIFTS
places the pair component in \(J_i\). The nonzero first projection
then holds at every label on a common rank-open by permutation
symmetry. Those are the relations and planes consumed in §2;
no statement identifies all of \(J_i\) with projections of the
global kernel.

## 3. Two small quantifier repairs in the use in §§2–3

**Selected lifts.** Work on the constant-rank irreducible generic
conormal bundle and, if desired, its auxiliary frame bundles for
the chosen local contact directions. To select a true relation
before permuting outside labels, choose a single nonstationary
kernel value at a maximum-rank marked point with free label orbit.
Extend it through that point via a pivot minor, clear the denominator
normalized to equal 1 there, and average over relabelings with a
polynomial weight equal to 1 at that point and 0 at the other
points of its finite orbit. Such a weight is a product of separating
linear affine forms. The resulting polynomial relation is equivariant,
still has the prescribed value, and remains in the literal kernel
because the kernel equation is a polynomial identity. Nonstationarity
of its first projective component is then a nonzero two-vector minor
on a common open for all labels. This is one way to implement the
manuscript's choice without assuming velocities and marks independent.

For any singleton, fix its position and its moving velocity, and
test first marks modulo its first mark and first velocity. All
outside first marks span, and any prescribed subset of \(a-2\)
has equal generic rank under the permutations fixing that singleton.
This gives the required independence. For the second test fix the
full and the other singleton labels; the tested span has dimension
at most \(a-2+2(k-1)<b\). The remaining marks span \(B\) generically and
are exchangeable, so the designated second mark escapes that span.
The simultaneous finite open intersection uses the shared family.
Apply the two contractions to one common relation, killing both
singleton lift and radial coefficients before using only the full
batch. The full batch is independent modulo its own radials by the
TORUS §1.1 argument: after modding out all chosen second marks,
independent first marks imply the second velocity at each full
label is in their span, then a separate projection modulo its own
second mark uses \(m\le b-a\) and the same permutation-rank argument
to force stationarity of that second velocity. The surviving first
velocities are killed by independence of the second marks.

**Correlated cuts.** At a fixed distinct tuple choose forms in
general linear position within its parent planes. The earlier-index
annihilators give a triangular evaluation ordered by total index,
including equal totals of distinct tuples (which must differ by a
smaller position). For any cuts choose bases with *last* pivot
index in the intersections with the list spans. Surviving products
have distinct highest total pivot tuples and earlier terms only.
A missing pivot costs at most \(B_{n-1}\) tuples; hence the rank
bound holds for **all** cuts. For the subsequent evaluations choose
first mark coordinates algebraically independent over the field
of the owners. If the evaluation on \(s\) chosen nonowners has rank
\(v<B'\), put the cuts in Grassmann charts using at most
\(G=\sum_i h_i'(q_i-h_i')\) scalar parameters. Adjoin the \(a v\)
coordinates of a basis of evaluations, and choose a nonzero
polynomial in the product span vanishing there, by elimination
over that field. It vanishes on all other \(s-v\) points, each of
which thus contributes at most \(a-1\) further transcendence degree.
The inequality \(as\le G+av+(a-1)(s-v)\) gives \(v\ge s-G\).
The cuts can depend on the very samples being tested; their
coefficients are charged in \(G\), not assumed independent.
Choose the minimizing subcode and its fixed support before
sampling any tuple. The supported owner loss and cut-cost average
require only uniform marginal positions conditional on distinctness.
See the previous local §§2–3 audit for the explicit final inequalities.

## 4. Where the other axes may consume this input

The local proof is not a certification of the all-axis stationary theorem.
In the frozen top-level graph there is at least one genuine smaller-axis
dependency: fc29f194:all-first-axes-from-25/PROOF.md point 2 uses the
outer-width theorem for \(25\le a\le47,\ b\ge400a\). At
b505b832:seven-eight-closure/PROOF.md, “Outer width”, the upper gap
strip goes to LINEAR_MIXED. Its §3 argument for (5) invokes the
long selection of MIXED_GROWTH §4, thence OLD_CODE_GROWTH §1,
which explicitly uses STATIONARY_FOURIER. LINEAR_MIXED also
states \(7\le a<25\) at \(b\ge1000a\).
Separately LINEAR_OUTER §5 uses the same input with advertised range
starting at \(a=5\), and FIVE_ROW §3 invokes OLD_CODE_GROWTH for
its fixed-axis lower-endpoint argument. These latter facts refer to
consumers of the general input, not a claim that the final partition
uses them at every small dimension. The a≥48 arithmetic replacement
does not independently repair those narrower first-axis uses.

**O.** The earlier LIFTS/CONTACT_FLAG global dimension identities and
all branches of the numerical FORTYEIGHT proof are not established by
this focused audit. No entire H3 completion, Lean check, or official
submission is claimed here.
