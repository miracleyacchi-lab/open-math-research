# Independent audit of the one-mixed-label reduction

2026-12-08 JST. Reviewed the complete [global proof](../global/PROOF.md),
including the final generic-symmetry addition, at SHA-256
cebbe2b89acaaacbc79cbbf8805e351b6636df1808157c785884df24f81963c3.
No gap found in its stated arithmetic, local application, or completion
criteria. The actual aggregate-rank/exterior nonvanishing condition
remains unproved. No additional numerical tests were run.

## 1. Arithmetic and local applicability

For even \(c=2p\), the identities
\(r=pt+1\), \(d_0=2ab-tD-2\), and
\(\sigma=L-pd_0\) are correct. A positive integer residual satisfies
\(d=d_0\le L/p<4\), giving \(d=1,2,3\). Its parity statements are
correct, and \(d\le a-1\) in all cases.

For odd \(c=2p+3\), \(\varepsilon=1\) would force \(k\ge2\).
Thus \(R=1\), \(r=cq+1\), and \(\sigma=L-c h\), where
\(h=ab-qD-1\). Positive \(h\) must equal one. Consequently the
residuals are two per pair and three for the triple, with total
\(\delta=c\le L\). No promotion rank for that triple is inferred.

The strict bound \(t<a\), needed by the low-own theorem, is explicitly
available in Section 1 of the retained canonical-allocation proof:
it states \(k>0\Rightarrow t_2\le a-1\).
The external count \(E=r-t\) includes the shared label and is positive.
The cited local theorem therefore applies to each pair on a simultaneous
actual-factor open. It proves graph images with injective projections;
it supplies no independence between those graphs.

## 2. Exact Hall–Rado statements and their quantifiers

For fixed common long factors and fixed own factors, \(K_i\) is a
line in this subsection. Every vector in

\[
S_i=\{M_i(x)F_i:x\in P_i\}
\]

is attainable by one actual first component, and those components
are independent parameters across blocks. The proof of the independent
representative criterion is valid. The auxiliary common space of
dimension \(e=\max_I(|I|-\dim\sum_{i\in I}S_i)\) also correctly proves

\[
\max_x\operatorname{rank}\Phi
=\min_I\left(p-|I|+\dim\sum_{i\in I}S_i\right).
\]

Zero or nongeneric choices do not cause a quantifier problem: any
maximal nonzero minor defines an open, which can be intersected with
the open of nonzero first components.

When the own factors may vary but the long pairs remain fixed, the
criterion using \(\mathcal T_i\), the span of all attainable vectors,
is also exact. A nonzero determinant in vectors from those spans
expands multilinearly into determinants of actual attainable choices.
At least one term is nonzero, and each selected choice uses only the
parameters of its own block. This is the reason they coexist; no
independence of the long pairs between blocks is assumed.

## 3. Generic permutation symmetry is used in the correct space

Permuting identical plane blocks together with their own labels acts
on the full common actual-factor parameter space and fixes the
distinguished label. Generic subset ranks thus depend only on subset
size. Intersecting their finitely many rank opens makes all values
hold at one tuple.

Submodularity then gives
\(2f(m)\ge f(m-1)+f(m+1)\). The sequence \(f(m)-m\) is concave,
so its minimum is an endpoint. Therefore equation (8a),

\[
\operatorname{rank}_{\rm gen}\Phi=\min(p,\rho),\qquad
\rho=\operatorname{rank}_{\rm gen}
 [M_i(e_{i0})F_i\ \ M_i(e_{i1})F_i]_i ,
\]

follows from the pointwise maximum-rank formula. It is important that
the paper states this only generically on the full parameter space.
The permutations generally do not preserve an arbitrarily fixed
tuple of long pairs. The single inequality \(\rho\ge p\) remains a
substantive unproved requirement.

## 4. The \(t=3\) claim and the coupled exterior coefficients

The distinct nonzero own-direction open is now explicit.
For \(t=3\), the ordered triples of projective directions in
\(\mathbb P^1\) are in one \(\operatorname{PGL}_2\)-orbit.
The coordinate change transports the kernel line and reparametrizes
the freely varying mixed component. Rescaling an own first vector
does not change its tangent subspace. Hence \(S_i\) is unchanged and
\(\mathcal T_i=S_i\), of dimension at most two. Cross-ratio freedom
begins only with more own directions; it is not a rank proof.

For residual dimension two or three, all columns in one block use
the same first component. Collecting the exterior polynomial gives
at most \(d_i+1\) coefficients for a pair, and at most ten for the
three-dimensional residual of a triple. The coordinates of different
blocks are disjoint sets of variables, so distinct tuples of local
monomials cannot cancel each other globally. Thus the nonzero
coefficient-wedge criterion (11) is necessary and sufficient.
Cancellations within each local coefficient are retained. Choosing
different first components for different basis vectors of one kernel
would be invalid, and the manuscript does not do so.

## 5. Both \(q=1\) branches are accounted for

For \(\varepsilon=0\), \(r=c+1\) gives
\(\sigma=L-c(S-c)\), where \(S=(a-1)(b-1)\).
Since \(0\le S-c\le1\), the nonboundary case has
\((a-2)(b-2)\le2\), yielding exactly \((3,3,3)\) and \((3,4,5)\).
This is an arithmetic reduction; the known exceptional case is not
declared completed.

For even \(c\) and \(\varepsilon=1\), \(t=3\) and
\(r=3c/2+1\) are a distinct branch. The inequality
\(2ab\le9L+5\) correctly yields \(a=5,6,7,8\) with respective
upper bounds \(b=32,13,10,8\). It does not cover the unbounded
\(a=4\) branch. The displayed family
\((4,6h+3,10h+2)\) has \(p=5h+1\), \(r=15h+4\),
\(d=1\), and \(\sigma=h+4\), as asserted.

## 6. Status relative to retained work

The odd positive-residual relation \(ab=qD+2\) agrees with the
retained 2026-12-06/full-mark-common-pencil/PROOF.md. That source
explicitly leaves the uniform heterogeneous joint rank unresolved.
No applicable theorem resolving the entire remainder-one slice was
identified in the primary sources already reviewed for this project.
This is a statement about the review's scope, not an assertion that
all relevant literature has been exhausted.

The current manuscript proves useful exact reductions and makes its
remaining actual-factor condition explicit. It proves neither a
universal \(k=1\) completion nor the full conjecture.
