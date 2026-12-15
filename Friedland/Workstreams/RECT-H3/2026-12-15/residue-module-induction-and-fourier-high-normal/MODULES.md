# Coupled Cauchy blocks for arbitrary quotient height and verified residue denominators

**M+C.** Work in strict rectangular H3 and let \(d=E-L\).
Write
\[
          d=vn,\qquad E=(vm+q)n,\qquad Z=vm+q,
          \qquad n\ge2,\quad 0<q<v,\quad \gcd(v,q)=1.
\]
Assume \(a\ge5,\ m\ge4v+20,\ Z\ge3(2v+a-2)\).
For every denominator \(v\) in the finite certified range \(2\le v\le18\), the actual critical tangent sum spans and gives the integer-grid
witness. The quotient height \(m\), common divisor \(n\), and normal
dimension \(d\) are not bounded. There is no separate support-rank
or perfect-budget hypothesis. This theorem is not a finite sampling
of H3 dimensions: finite local seeds are propagated by a rank induction
to arbitrary \(m\), and then by actual normal-space gluing to arbitrary \(n\).

The proof uses the pinned 2026-12-04 multiple-cut graph model and
linear Hall--Rado, and generalizes the prior coupled two-row ray.
To avoid confusing \(v\) with a point coordinate, use
\(\tau_i\) for the distinct nodes of the Cauchy chart.

## The local seed and its unbounded rank induction

For each \(1\le\ell\le v\), set \(z_\ell=\lfloor\ell Z/v\rfloor\)
and \(M=Z-v\). A large module has \(M\) second-factor coordinates and
\(v\) basis functions on them, with value row \(T_j\in\mathbb C^v\)
at coordinate \(j\), where \(\sum_s T_{js}=1\).
All distinguished marks being used are outside this module.
For \(\ell\) Gale rows and \(z_\ell\) selected marks, its matrix
has \(v z_\ell\) columns indexed by \((i,s)\). In row \(g\)
of the Gale system the column is \(G_{gi}\) times the vector
\[
 (e_s,\ (K_{ij} T_{js})_{j=1}^M),\qquad
 K_{ij}=\frac{w_j-w_i}{\tau_i-\tau_j}.
\]
The first \(v\) components are actual \(R\)-basis coordinates,
and the other components are actual \(Q\) coordinates from the
graph construction. The target dimension is \(\ell Z\).

At \(m=2\) the provided exact finite-field seed verifier gives
full column rank modulo 1009 for every certified triple
\((v,q,\ell)\). The listed nodes differ modulo the prime across
the selected marks and target coordinates, so clearing the
denominators gives a nonzero minor over characteristic zero.
The functions on the module are independent: otherwise a
nonzero linear combination \(x\) of basis coefficients with
\(T_j x=0\) for every \(j\), multiplied on label \(i\) by a nonzero
scalar relation among the \(G_i\), would give a column dependence.
Such a scalar relation exists since \(z_\ell\ge2\ell>\ell\).
The verifier fixes \(v,q,\ell\) and tests one matrix size,
not a tensor of the dimensions in the theorem. The replay contains
1,242 successful rectangular base rank tests for all 101 coprime residue
pairs \((v,q)\) with \(2\le v\le18\) and every \(1\le\ell\le v\).

When \(m\) increases by one, \(M\) increases by \(v\) and
\(z_\ell\) by \(\ell\). Retain the old data. Add \(v\) target
coordinates with evaluation rows \(e_1^t,\ldots,e_v^t\), and
\(\ell\) selected marks with Gale columns
\(e_1,\ldots,e_\ell\). Take the new nodes
\(\tau_0+\varepsilon\alpha_j\) for targets and
\(\tau_0+\varepsilon\beta_i\) for marks, with all distinct
offsets and \(\tau_0\) distinct from the old nodes. Choose the
new target \(w_j=1\) and new marked \(w_i=0\).
Keep a nonzero maximal-column minor from the previous step
and append the \(v\ell\) new target rows and all new columns.
Multiply only the new rows by \(\varepsilon\). In the limit
their old-column block vanishes; their new-column block is
diagonal up to ordering, with nonzero entries
\(1/(\beta_i-\alpha_j)\). The old part of the minor is unchanged;
its new columns have finite limits. Hence the scaled determinant
has a nonzero limit and the desired actual full column rank
holds on a nonempty open. This proves rank for every \(m\ge2\).
It also gives independence of the columns for every subset of
the \(z_\ell\) labels. No common node collision is used as an
actual specialization at the end.

## Within the actual graph model

The target dimensions satisfy \(L=(Z-v)n\),
\(b=(Z-v)n-(a-2)\). Put \(\eta=a-2\).
By \(Z\ge3(2v+\eta)\), \(n\ge2\) and \(m\ge4v+20\) we have
\(d\le b-2\) and \(b-d-1\ge a-3\). Thus the actual multiple-cut
model uses \(u=a-3\), enlarged dimension \(H=d+u\), and
\(F\) of dimension \(H+1=vn+\eta\), with no additional graph
coordinates beyond the \(R,Q\) description. The actual normals
\(K_i\) can independently be chosen as \(d\)-planes inside
the enlarged \(T_i\), by the \(u\) cut functionals in the
pinned graph theorem.

Use \(n-2\) large modules as just proved, and \(g=2v+\eta\)
small modules. The small modules have total size \(2Z-g\),
distributed in balanced positive integer sizes \(b_j\)
(differing by at most one); they contribute one indicator
function each to \(F\). Each large module contributes \(v\)
functions summing to its indicator, so \(\beta\in F\).
The total coordinate and function counts are
\[
 (n-2)(Z-v)+(2Z-g)=b,\qquad (n-2)v+g=vn+\eta.
\]
For the \(\ell\)-row block put all \(z_\ell\) selected labels
in the small modules, in balanced counts \(q_j^{\,0}\).
This is possible since \(\lceil Z/g\rceil\le
\lfloor (2Z-g)/g\rfloor\) whenever \(Z/g\ge3\).

## Every subset of the selected marks

Take an arbitrary subset of size \(x\le z_\ell\).
By the large module rank result their enlarged sum in
\(V^\ell\) contributes \((n-2)vx\) independent local dimensions
from the large modules. Let \(q_j\le q_j^{\,0}\) be the
number of its labels in small module \(j\), so \(\sum_jq_j=x\).
The small module has generic rank at least
\[
          \min\{x-q_j,\ \ell(b_j+1)\}.
\]
Indeed only outside marks contribute its indicator, whose scalar
column is \((1,(K_{ij})_j)\). Specialize \(w_i=0\) on these outside
labels and \(w_j=1\) in this module. The columns are Cauchy with
one constant coordinate; any \(b_j+1\) are independent generically
by the Cauchy minor and sending one outside node to infinity.
Distribute the selected columns among the \(\ell\) coordinate
directions of \(G_i\) to witness the stated rank. This is a
nonempty rank-open condition for that module and subset.
Different witnesses may specialize the same parameters differently:
the finitely many opens intersect in the common irreducible
parameter chart. In large modules likewise one may choose node
values separately to witness each open, without using repeated
nodes in the final actual configuration.

Let \(C_j=\ell(b_j+1)\), and \(x_0=\max_j(C_j+q_j^{\,0})\).
We have \(\sum_jC_j=2\ell Z\) and
\[
 x_0\le \ell\lceil2Z/g\rceil+\lceil z_\ell/g\rceil
     \le \frac{\ell}{v}\frac{2v+1}{2v+\eta}Z+\ell+1
     \le \frac{2\ell Z}{2v+1}.
\]
For the last inequality it suffices to use \(\eta\ge3\),
\(\ell+1\le2\ell\), and
\(Z\ge 2v(2v+1)(2v+3)/(2v-1)\); this follows from
\(m\ge4v+20\) since for \(v\ge2\) the right side equals
\(4v^2+10v+16v/(2v-1)\).
When \(x\le x_0\), the concave function
\(\sum_j\min(x,C_j)\) lies above the segment joining
\(0\) and \(2\ell Z\) at \(x_0\). Subtracting the total \(x\)
of the \(q_j\)'s gives at least \(2vx\).
When \(x\ge x_0\) every small module is saturated and
\(2\ell Z\ge2vx\) by the definition of \(z_\ell\).
So the entire enlarged sum has dimension at least \(vn x=dx\)
for every subset. Apply linear Hall--Rado to \(d\) copies of
each enlarged space \(G_i\otimes T_i\), giving the \(d\)-planes
for the actual cuts and an injective block on \(z_\ell\) labels.
The nonzero minors persist in the genuine pair model and
intersect the spectral open required to realize its pairs.

## Global row budget and example scope

Let \(h=r-c\), and write \(h=jv+\ell\) with \(0\le\ell<v\).
Use \(j\) full blocks of capacity \(Z\) and one of capacity
\(z_\ell\) if \(\ell>0\). This gives exactly
\[
    j Z+\lfloor\ell Z/v\rfloor=\lfloor hE/d\rfloor\ge r .
\]
Choose disjoint actual label supports, truncate any underfilled
blocks, and intersect the proved rank opens on the common pair
configuration. There are enough labels to realize any full
block if needed, since \(a\ge5,\ b\ge (Z-v)2-\eta\) and
\(Z\ge3(2v+\eta)\) imply \(r=ab-Zn\ge Z\).
The normal-space/Gale equivalence, allowing full row rank
on a generic open, and actual maximal-minor interpolation
give full tangent rank and the required integer witness.

For each certified \(v,q\), these hypotheses describe infinitely
many admissible negative shapes: fix any \(a,m\) satisfying
the displayed bounds, take \(n\) large, put
\(b=(Z-v)n-\eta\) and \(c=\lfloor abL/E-L\rfloor\).
The interval length \(abL/(E(E+1))\) tends to
\(a(1-v/Z)^2>1\), so this choice realizes the prescribed \(E\).
Also \(c/b\to a(1-v/Z)-1\) lies strictly between \(1\) and
\(a-1\), and \(c/E\to [a(1-v/Z)-1](1-v/Z)>1\).
Thus any defect in this family would be strictly noncontained,
and it is ruled out. Finally \(L<E<2L-2\) for large \(n\).
The theorem does not settle denominators outside the certified
base range, arbitrary larger deficit ratios, or all strict H3.
