# Independent audit of generic corank divisibility

2026-12-07 JST. Scope: the generic corank theorem used by the dynamic quota
construction, its exact logical use, and the single-count primitive-degree
filter on the previously unresolved multiples-of-five subfamily.

Status: independent mathematical review. No Lean kernel execution, no official
checker, no new proof of the full Friedland conjecture. The geometric dynamic
quota cap itself is outside this audit and is not certified by this document.

**Current-session update:** the subsequent arbitrary-core construction in
ARBITRARY_CORE_UNBALANCED_EXTENSION.md closes the displayed perfect family
for every \(t\geq4\), including \(5\mid t\), conditional on its separately
audited geometric transfer. The restriction studied in Sections 3--4 below
is a limitation of the *earlier fixed-core cap and its arithmetic filters*,
not a claim that those multiples of 5 remain open after the new construction.
The integer argument of the subsequent construction was independently
checked after this original divisibility audit; see Section 5 below.

## Sources inspected

- Pinned source:
  Friedland/Research/2026-12-05/primitive-plucker-corank-divisibility/PROOF.md,
  commit a1386f89391f46be2f089911b67730a2fb7eedca,
  Git blob 965e0221dfdaf98b1813348844c343cfeddcc734.
- Earlier independent formulation:
  Friedland/Research/2026-12-03/plucker-divisibility/PROOF.md,
  retrieved blob ca5ba13c65dbbce09ff822154fb868134b14466e.
- Stronger existing degree/curvature work:
  Friedland/Research/2026-12-05/full-tangent-curvature-joint-degrees/PROOF.md,
  blob 328bd28a39e46226b1f7f54b18937b1a9b7f52e5.
  This was inspected to avoid presenting its stronger filters as new.
- Shared-factor degree-distance work:
  Friedland/Research/2026-12-03/degree-distance/PROOF.md,
  retrieved blob de82227ff3f788ba294d51e7556a53855ca74b96.
- Dynamic-quota source:
  Friedland/Research/2026-12-07/assigned-dynamic-quota-sharing/PROOF.md,
  blob 6d6179f538780ab6c632eba8535b19e8426d9bb6.
- VERIFICATION.md, blob bcec3ec0a1c0ed584594f683baf2ca583a594cfb;
  RESEARCH_WORKFLOW.md, blob 31654a76c02d8d9d5108cc31f32268eb530e61c2.
- Primary background: Friedland, *On the generic and typical ranks of
  3-tensors*, arXiv:0805.3777v5; Abo--Ottaviani--Peterson, *Induction for
  secant varieties of Segre varieties*, arXiv:math/0607191v3, Lemma 2.2.
  The latter gives the actual affine Segre tangent formula. Neither paper
  is being cited here as the source of the specific new divisibility theorem.

The relevant proof was reconstructed below without assuming any quota,
strip-rank, residual-transversality, or finite-field sampling claim.

## 1. Exact theorem and independently checked proof

Let \(A,B,C\) be complex vector spaces of positive dimensions \(a,b,c\).
Let \(r\geq1\). Regard all entries of
\((x_i,y_i,z_i)_{i=1}^r\) as algebraically independent variables, and set

\[
S=\sum_{i=1}^r
\bigl(A\otimes y_i\otimes z_i
 +x_i\otimes B\otimes z_i
 +x_i\otimes y_i\otimes C\bigr),\qquad
\delta=abc-\dim S.
\]

Here dimension is over the rational-function field; it equals the dimension
on a nonempty Zariski-open set of actual complex factors. Then

\[
\operatorname{lcm}\bigl(\gcd(r,a),\gcd(r,b),\gcd(r,c)\bigr)\mid\delta.
\]

The case \(\delta=0\) is immediate. Suppose \(\delta>0\).
Write \(R=\mathbb C[\text{all factor entries}]\) and \(K=\operatorname{Frac}R\).
The annihilator \(H=S^\perp\) is a \(\delta\)-dimensional \(K\)-subspace of
\(A^*\otimes B^*\otimes C^*\). Wedge a \(K\)-basis, clear denominators, and
divide the resulting polynomial coordinate tuple by its common gcd. This
gives a nonzero primitive tuple
\(\Omega\in R\otimes\bigwedge^\delta(A^*\otimes B^*\otimes C^*)\).

**Primitive uniqueness.** If two primitive tuples represent the same
\(K\)-line, their scalar ratio lies in \(\mathbb C^*\). Indeed, at every
irreducible polynomial \(\pi\), the minimum coordinate valuation of either
tuple is zero; the valuation of the scalar ratio is therefore zero. The
only units of \(R\) are the nonzero complex constants. Zero coordinates
cause no problem because the minimum is taken over the nonzero coordinates.

**Independent multihomogeneity.** Rescaling one factor vector, say \(z_i\),
by any \(\lambda\in\mathbb C^*\) preserves \(S\) and \(H\). It is a polynomial
ring automorphism, so the substituted tuple remains primitive. Primitive
uniqueness says it is a scalar multiple of \(\Omega\). Comparing its finitely
many nonzero monomial coefficients shows that every monomial in every
coordinate has the same degree \(d_{c,i}\) in the entries of \(z_i\).
The same holds for each \(x_i,y_i\).

**Equal degrees across labels.** A simultaneous permutation of the triples
preserves \(S\). Again using primitive uniqueness, the degrees
\(d_{c,i}\) are all equal to one nonnegative integer \(d_c\).
Thus the total degree in the third factors is \(r d_c\).
The possible constant sign from a label permutation does not affect degrees.

**Special-linear covariance and its scalar.** For \(g\in\mathrm{SL}(C)\),
put \(L(g)=1\otimes1\otimes g^{-T}\). Directly from the tangent formula,

\[
\Omega(x,y,gz)=\chi(g)\,\bigwedge^\delta L(g)\,\Omega(x,y,z).
\]

Both sides are primitive polynomial tuples: an invertible constant linear
coordinate transformation preserves their common-divisor ideal. Therefore
\(\chi(g)\in\mathbb C^*\), and composition makes \(\chi\) multiplicative.
For an elementary unipotent \(g(t)=I+tE_{ij}\), multiply the equation by the
inverse exterior transformation and inspect a fixed nonzero monomial
coefficient of \(\Omega\). This expresses \(\chi(g(t))\) as a polynomial in
\(t\), because \(g(t)\) and \(g(t)^{-1}\) have polynomial entries.
Since \(\chi(g(t))\chi(g(-t))=1\), this polynomial is the constant 1.
Elementary unipotents generate \(\mathrm{SL}_c(\mathbb C)\) for \(c\geq2\),
so \(\chi=1\). For \(c=1\), the desired congruence is trivial.

**The center gives the congruence.** For a primitive \(c\)-th root of unity
\(\zeta\), \(g=\zeta I\) lies in \(\mathrm{SL}(C)\).
The left side scales by \(\zeta^{r d_c}\), while the right side scales by
\(\zeta^{-\delta}\). Thus

\[
c\mid r d_c+\delta,\qquad \gcd(r,c)\mid\delta.
\]

Repeat for the other two axes and take the least common multiple.

**Audit finding:** no mathematical gap was found in this theorem. In
particular, the proof does not assume that the conormal itself has a
polynomial basis, only that its one-dimensional exterior line has a
primitive polynomial representative. It does not require a genericity
assumption about any numerical sample.

## 2. The distinction between generic and specialized corank is essential

The theorem is false if its \(\delta\) is replaced by the corank of an
arbitrary fixed sample. For \(a=b=c=r=3\), take two marked triples equal
to \((e_1,e_1,e_1)\) and the third equal to \((e_2,e_2,e_2)\).
Each of the two distinct tangent spaces has dimension 7. Their coordinate
supports are disjoint (a coordinate has at least two indices equal to 1,
or at least two equal to 2, but cannot satisfy both). Their sum has rank 14
and corank 13, which is not divisible by \(G=3\).

In the same format, the three coordinate triples
\((e_j,e_j,e_j)\), \(j=1,2,3\), give three disjoint seven-dimensional
tangents. Rank 21 is also the universal dimension upper bound \(3\cdot7\).
Hence the generic corank is exactly \(27-21=6\), divisible by 3.

Consequently the permissible application is

\[
\delta_{\rm generic}\leq B,\quad G\mid\delta_{\rm generic},\quad B<G
\quad\Longrightarrow\quad \delta_{\rm generic}=0.
\]

It is not necessary, and is generally false, that a limiting or specialized
matrix's own corank is a multiple of \(G\).

If a matrix built from integer factors has rank \(R\) modulo a prime \(p\),
one of its \(R\)-minors is a nonzero integer. Its complex rank is at least
\(R\), so \(\delta_{\rm generic}\leq abc-R\). This can be combined with
divisibility. A deficient modular sample by itself gives no lower bound
on generic complex corank.

For the original square bounded-witness predicate, full generic tangent
rank implies some \(N\times N\) minor of the actual Jacobian is a nonzero
polynomial, where \(N=am^2\). Each Jacobian entry has total degree 2, so
the minor has total degree at most \(2N\), and hence degree at most \(2N\)
in each individual factor coordinate. Polynomial grid nonvanishing over
characteristic zero provides factor coordinates in
\(\{0,1,\ldots,2N\}\), exactly the values represented by
\(\mathrm{Fin}(2am^2+1)\). This last step needs a valid full-rank minor of
the original Jacobian; divisibility alone does not supply a corank bound.

## 3. The previous perfect family: exact arithmetic and a limitation result

Put \(t\geq4\),

\[
w=6t-5,\quad v=2t-1,\quad
a=8t^2,\quad m=vw,\quad r=t^2w^2,\quad
g=\gcd(t^2,w).
\]

Then \(\gcd(t,v)=\gcd(w,v)=1\), because \(w=3v-2\) and \(v\) is odd.
It follows exactly that

\[
\gcd(r,a)=t^2,\qquad \gcd(r,m)=w,\qquad
G=\frac{t^2w}{g}.
\]

The prior dynamic-quota paper claims a geometric cap

\[
B=6t^2(t-1)=t^2(w-1).
\]

Conditional on that cap being independently valid, its claimed implication
for \(5\nmid t\) is correct: a common prime divisor of \(t^2,w\) must divide
5, so \(g=1\), and \(G-B=t^2>0\).

For \(5\mid t\), \(g\geq5\). Since \(g\mid w\), \(g\leq w\), and the
positive multiples of \(G\) allowed by the cap are exactly

\[
\delta=jG,\qquad 1\leq j\leq g-1.
\]

This follows from \(B/G=g-g/w\in[g-1,g)\).
More explicitly, \(g=25\) if \(t\equiv5\pmod{25}\), and \(g=5\) for all
other multiples of 5. Indeed, if \(25\mid t\) then \(v_5(w)=1\).
If \(t=5u\) with \(5\nmid u\), the available exponent from \(t^2\) is 2,
and \(v_5(w)\geq2\) exactly when \(u\equiv1\pmod5\).
There are therefore respectively 24 or 4 positive arithmetic candidates.

**Limitation theorem for the existing single-count degree filter.**
Every one of these positive candidates survives criterion (D) in Section 2
of the pinned primitive-Pluecker proof. Thus merely adding that known
single-count degree filter cannot close this remaining subfamily.

Proof: these are perfect formats, so \(\Delta=0\). For every
\(0<\delta\leq B\),

\[
B<r-a,\qquad B<r-m.
\]

For the first inequality, subtract to obtain
\(t^2(w^2-w-7)>0\). For the second, subtract to obtain
\(t^2(w^2-w+1)-vw>0\); for \(t\geq4\), \(t^2\geq v\) and
\((w-1)^2>0\) already imply it.
Hence the ceiling in each orientation is exactly 1.

For the \(a\)-axis, \(\gcd(r,a)=t^2\), so the least positive solution of
\(r d_a+\delta\equiv0\pmod a\) is at most \(a/t^2=8\).
The degree upper bound is \(2m-3\geq8\).
For either \(m\)-axis, the least positive solution is at most
\(m/w=v=2t-1\), while the degree upper bound is \(a+m-3\geq v\).
All congruences are solvable because \(\delta\) is a multiple of \(G\).
Thus all three inequalities in (D) hold.

This is a limitation of this particular necessary-condition filter. It does
not assert that such positive coranks occur geometrically, that all known
stronger filters fail, or that the multiples-of-five subfamily is defective.

## 4. Further restrictions: what this audit establishes and leaves open

The already-recorded full-tangent curvature paper has stronger joint
degrees, Hessian bounds, neighbor-count congruences and a cross-count
integer feasibility test. Its particular **one-step** filter also leaves
every candidate in Section 3 feasible. This is an algebraic statement about
the filter, not an independent certification of its geometric proof.

To prove it, put \(d=a+2m-2=8v^2\), and let \(d_a,d_m,d_m\) be the least
positive degree residues. In the curvature paper, the final-step bound is

\[
M(\delta)=\min\left(
d-2\nu,\ d-1-\left\lceil(d_a+2d_m)/2\right\rceil
\right),
\]

where
\(\nu=\min\{1\leq p\leq a-1:p(a+m-2-p)\geq r\}\).
The choice \(p=2t^2\) is allowed and satisfies

\[
p(a+m-2-p)-r=t^2(28t-19)>0.
\]

Thus \(\nu\leq2t^2\). Together with \(d_a\leq8,d_m\leq v\), this gives

\[
M(\delta)\geq M_0:=28t^2-32t+8.
\]

The preceding-count modulus is exactly

\[
H=G(r-1)=
\begin{cases}
8v,&t\text{ odd},\\
v,&t\text{ even}.
\end{cases}
\]

For this, \(v\mid r-1\), \(\gcd(r-1,w)=1\), and
\(\gcd(r-1,8t^2)=8\) or 1 according to the parity of \(t\).
If \(\delta\leq M(\delta)\), choose \(\mu=\delta\).
Otherwise choose the largest integer
\(\mu\leq M(\delta)\) with \(\mu\equiv\delta\pmod H\).
Then

\[
\mu\geq M_0-H+1
\geq28t^2-48t+17\geq4t^2>0.
\]

In either case \(1\leq\mu\leq\min(\delta,M(\delta))\).
Also \(r-m>B\geq\delta\geq\mu\), so the paper's truncated triangular
bound is the ordinary \(\mu(\mu+1)/2\).
For \(\mu=\delta\) it is at least \(\delta\); otherwise it exceeds
\(8t^4>B\geq\delta\). Thus the preceding-count congruence and one-step
curvature inequality are simultaneously feasible for every candidate.

The full cross-count feasibility test is stronger and has not been ruled
out for the whole family here. For the first unresolved member \(t=5\),
however, \(\delta=G=25\), \(\mu=25\), and all preceding relation dimensions
zero is an explicit feasible abstract sequence for that test too: its
last positive jump satisfies every bound. This is an abstract necessary-
condition witness, not an example of an actual defective tensor.
The geometric curvature theorem would itself require its own independent
review before using it as a new proof.

The primitive-center argument itself gives only the displayed gcd divisor:
equal dimensions or exchanging the two equal axes does not by itself
produce a larger scalar center. Label permutations can contribute a
constant character but do not change the factor multidegrees, and no
stronger divisor has been proved here. In particular, no step justifies
replacing the correct \(G=t^2w/g\) by \(t^2w\) when \(5\mid t\).

The old filters therefore require a stronger valid corank cap or additional
information to decide this subfamily. The current session's enlarged-core
construction supplies such a stronger cap, namely zero. The generic corank
divisibility theorem can be retained as a sound dependency, but its validity
does not validate any downstream quota or simultaneous-transversality lemma.

## 5. Independent review of the subsequent all-\(t\) integer construction

The argument in ARBITRARY_CORE_UNBALANCED_EXTENSION.md was checked from its
formulas rather than inferred from the 10,000-entry arithmetic log.
For \(t\geq4\), its enlarged core

\[
h=3t^2-t+1,\quad k=9t^2,\quad
W=9t^2-15t+4,\quad e=t^2+t-2,\quad
A=27t^2-36t+9,\quad H=h-1
\]

satisfies exactly \(r=sW+k\), \(e=d-h\), \(A=h^2-k-eW\).
Here \(L=t^2-t+1\geq13\), \(k\leq h^2\), \(h\leq d\), and
\[
Q-6H=t^2(9t^2-6t-20)+4t+1>0.
\]
The \(3t^2\) pairs with two core labels and \(t^2\) pairs with three
use exactly \(s=4t^2\) pairs and \(k\) labels.
Their proposed residual sums equal \(M_z=2zH\), and each scalar residual is
at most \(J_z=z(2H+1-z)\). For even \(t\), the two equal halves in each
class make the \(+1,-1\) scalar adjustments cancel exactly; \(H\) is even
and \(A\) has precisely the parity required by this adjustment.

The integer demands \(D_{ij}=(A-R_{ij})/2\) consequently satisfy
\[
D_{ij}\geq82,\qquad
D_{ij}\leq(21t^2-34t+10)/2,\qquad
\sum_i D_{ij}=kW/2.
\]
Choosing \(q_3=1\) or 2 according to \(W\bmod4\) makes
\(q_2=(W-6q_3)/4\) integral and \(q_2\geq t^2\).
At either scalar angle, the proposed lower and upper choices for \(y_i\)
differ by exactly 2 and have parity \(D_i\). Their total interval contains
\(q_3k\) and has its parity, since
\[
kW/2-q_3k=2k(q_2+q_3).
\]
Increasing the appropriate number of entries by 2 therefore achieves
\(\sum_i y_i=q_3k\), without a matching or subset-existence assumption.
Then \(x_i=(D_i-3y_i)/2\) is a nonnegative integer,
\[
y_i\leq6\leq q_3L,\qquad
x_i\leq D_i/2<(21/4)t^2<13t^2\leq q_2L,
\]
and \(\sum_i x_i=q_2k\).
The equality \(A-4x_i-6y_i=R_i\) is exact.

**Integer-audit finding:** no arithmetic gap or parity exception was found.
The argument covers all \(t\geq4\), including every multiple of 5, and
requires no generic-corank divisibility rounding. Its remaining dependency
is the actual arbitrary-core geometric transfer, reviewed separately by
the geometric-audit agent; no Lean or official-checker claim is added here.
