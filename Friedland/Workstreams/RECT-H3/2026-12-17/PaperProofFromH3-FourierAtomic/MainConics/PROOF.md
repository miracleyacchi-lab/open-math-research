# Stationary Fourier, main conic witness: the pure second arms are actual arms

This is the high first-space branch of the one-batch lemma in fixed
[STATIONARY_FOURIER](https://github.com/miracleyacchi-lab/open-math-research/blob/d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69/Friedland/Workstreams/RECT-H3/2026-12-16/affine-fiber-and-split-global-ranks/STATIONARY_FOURIER.md).
It separates the true rank witness, the temporary virtual test list,
and the deletion to the exact number of physical marks. No Lean result
or general H3 conclusion is asserted.

## Statement and specific input

Let \(A,B,Z\) be complex spaces of dimensions \(a,b,e\), and let
\[
 1\le e\le b,\quad 1\le t=qe+s\le r,\quad
 q\ge1,\quad 0\le s<e,\quad tb\le e(ab-r),\quad a\ge2q+3.
\]
For an ordered list of \(r\) pairs \((x_\ell,y_\ell)\) and of \(t\) codes
\(z_\ell\in Z\), write \(R_0=\langle x_\ell\otimes y_\ell:\ell\le r\rangle\)
and \(U_\ell=\operatorname{im}(x_\ell\otimes B\to (A\otimes B)/R_0)\).
There is a nonempty principal open in the affine pair/code space such
that the \(r\) marked radials are independent, \(\dim U_\ell=b-1\)
for every selected label \(\ell\le t\), and
\[
 \bigoplus_{\ell\le t}U_\ell\ \longrightarrow\
 ((A\otimes B)/R_0)\otimes Z,\qquad
 (u_\ell)\longmapsto \sum_{\ell\le t}u_\ell\otimes z_\ell
\]
is injective. The same holds with any specified subset of these selected
labels retained in the displayed map, **without deleting any of the
\(r\) radials**. This is the premise a batch with load below capacity
uses. Here the atomic cyclic recurrence test is stated precisely in
MF8 below; the neighboring short first-space branch \(a\ge q+3\) uses
a different realization and is not inferred from this one.

## MF1–MF2. Integral groups, and the raw-rank formulation

**MF1 (the exact \(s=0\) witness).** Take \(e\) groups of \(q\) labels
with respective coordinate codes \(E_i\). For one group choose its
\(q\) first marks independent, spanning \(X\) of dimension \(q\), and
the group's second marks nonzero. The other \(r-q\) pair radials can be
chosen independent after projection to \((A/X)\otimes B\): choose
coordinate rank-one products there, and lift their first factors.
Indeed \(qb\le ab-r\) from \(tb\le e(ab-r)\), whence
\(r-q\le(a-q)b\). It follows that \(R_0\cap(X\otimes B)\) is exactly
the span of the selected group's own radials. Because the \(q\) first
marks are independent, \(X\otimes B\) is the direct sum of their
\(x_\ell\otimes B\). The quotient by these \(q\) separate own lines
has precisely the direct sum of \(q\) spaces of dimension \(b-1\).
This is a nonempty rank-open for this group's data in the **same**
affine \(r\)-pair space, not an assertion that its witness equals
those of other groups. The product of finitely many nonzero witness
minors is nonzero, so all group opens can hold at once. Different
coordinate codes then occupy disjoint summands of \(Z\).

**MF2 (determinant certificate).** To see such opens before forming a
quotient, include all \(re\) copies of the \(r\) actual pair radials, in
each coordinate direction of \(Z\), in a raw matrix. For each selected
\(\ell\), choose an index \(j_\ell\) with \(y_{\ell,j_\ell}\ne0\), and
add \(x_\ell\otimes f_j\otimes z_\ell\) for \(j\ne j_\ell\). The base
vectors \(f_j\) are a fixed coordinate basis of \(B\). The class of the
omitted direction is a linear combination of the other classes by the
radial relation and \(y_{\ell,j_\ell}\ne0\). Thus independence of the
raw concatenation certifies the three genuine claims in the statement.
All entries are polynomials in the unrestricted marks, and the
\(\prod_\ell y_{\ell,j_\ell}\) chart condition and one maximal nonzero
minor give one principal open. The \(s=0\) proof supplies the minors for
each group using the identical formulation in its one code coordinate.

## MF3–MF6. Main conics, true radials and the column quotients

**MF3 (indices and physical ownership).** Now \(0<s<e\). Index the
second basis \((f_j)\) by \(j\in\mathbb Z/b\), the code basis \((E_i)\)
by \(i\in\mathbb Z/e\); use primitive roots \(\xi,\zeta\) of these orders.
Set
\[
 v_i=\xi^i,\quad \varphi_k=\sum_i v_i^k E_i,\quad
 I=\{\lfloor \ell e/s\rfloor:0\le\ell<s\},\quad
 d=\lfloor b(e-s)/e\rfloor,\quad
 F=\{\lfloor\ell b/d\rfloor:0\le\ell<d\}.
\]
Here \(1\le d<b\): the lower bound follows from \(b\ge e\) and
\(e-s\ge1\), and the upper from \(s>0\). Divisions in the two sets are
therefore defined, and the successive entries are strictly increasing
because \(e/s,b/d\ge1\), yielding the stated cardinalities. Allocate
one list of \(e\) base labels (codes \(E_i\)), one list of \(s\) extra
labels (codes \(\varphi_k\), \(k\in I\)), and \(q-1\) ordinary lists
of \(e\) labels (one of each \(E_i\) in every list). The total is \(t\).
Within each list use distinct coordinate second factors \(f_j\);
these injections exist since \(s<e\le b\). Across lists, reuse of a
column is allowed.

**MF4 (five-dimensional main first space).** Start with two separate
three-spaces and take their direct sum modulo the line identifying
\(B(0)\) with \(A(1)\). In the respective spaces write
\(B(t_0)=(1,t_0,t_0^2)\), \(A(t_0)=(1,t_0,t_0^2)\), using these names
for vectors on the two different conics. The two inclusions stay
injective and their intersection in the quotient is exactly the shared
line. Add \(q-1\) independent ordinary two-spaces, and a complement up
to dimension \(a\); the space used has dimension \(5+2(q-1)=2q+3\).
The base first marks are \(B(v_i)\); the extra first marks are
\(A(w_k)\) for distinct \(w_k\notin\{0,1\}\). The radial vector later
used for all added Fourier labels is \(w=A(\infty)=(0,0,1)\).
Use distinct projective first marks within each ordinary list in its
own two-space.

**MF5 (onto column map, owners in its exact kernel).** In column \(j\)
let \(\lambda_j\) and \(\eta_j\) be the base and extra parameters of
its owner, if present, and otherwise choose a dummy off the respective
finite lists. Require \(\lambda_j\ne0,\eta_j\ne1\).
Put \(u_j=u\zeta^j\) with \(u\ne0\); avoid separately \(1-u_j v_i=0\).
For the two main output coordinates define
\[
 \pi_j B(T)=(T-\lambda_j)(1-u_jT,1),\qquad
 \pi_j A(T)=\rho_j(T-\eta_j)(1,T),
 \quad \rho_j=-\lambda_j/(1-\eta_j).
\]
The component polynomials have degree at most two, so specify linear
maps on the three-space coordinates. The displayed scalar makes the
two maps agree on the shared vector:
\(\pi_j B(0)=-\lambda_j(1,1)=\pi_j A(1)\).
The images of \(B(0)\) and \(B(\infty)\), the latter
\((-u_j,0)\), span both main coordinates. Also
\(\pi_j w=\rho_j(0,1)\ne0\). For each ordinary plane use one output
coordinate with a functional killing its owner (if present), and
no other first mark of that list. Such a functional exists because
the marks in the plane are distinct projective lines, and a generic
functional works without an owner. Send unused dimensions to zero.
Thus \(\pi_j\) is onto \(q+1\) coordinates; it kills all owners.
The owners are an independent list: the two conic owners, when
present, are outside the common line (their parameters are
\(v_i\ne0\), \(w_k\ne1\)); ordinary owners lie in the pairwise disjoint
added planes. In each column extend the owners themselves to a basis
of \(\ker\pi_j\), of dimension \(a-q-1\).

**MF6 (baseline and additional true radials).** Pair each kernel
basis vector with \(f_j\) as an actual marked radial. This is an
independent list of \((a-q-1)b\) true rank-one products, and contains
every selected pair. Its span is exactly
\(\bigoplus_j\ker\pi_j\otimes\langle f_j\rangle\). After quotienting by
this baseline, add the \(d\) true radials
\[
  w\otimes \sum_{j\in\mathbb Z/b}\zeta^{h j}f_j,\qquad h\in F .
\]
Their images are supported in the last main coordinates of the
columns, with nonzero factor \(\rho_j\) in column \(j\).
Independence of the \(d\) images follows already from independence
of distinct columns of the Fourier matrix on \(\mathbb Z/b\).
For their **coded copies jointly with the selected pure arms**,
MF7–MF8 give the stronger required independence.

## MF7–MF8. Temporary test columns and exact Fourier reduction

**MF7 (column pivot step).** A selected label with ownership at \(j_0\)
contributes only its \(b-1\) directions at \(j\ne j_0\). Temporarily at
\(j_0\) adjoin a **virtual** column: in a base or extra list use the
nonvanishing normalized formal direction from the formula after
removing \(T-\lambda_j\) or \(T-\eta_j\), respectively; in an ordinary
list use its ordinary output axis with that label's code. These
virtual columns are not tangent or radial rows. At a nonowner column
the same normalized direction is a nonzero scalar multiple of the
physical arm column. This includes dummy columns, because their
parameters are off the list. Consequently the normalized, enlarged
test list contains all physical columns up to nonzero rescaling.

The ordinary labels independently pivot in their own coordinates with
the \(e\) coordinate codes, so their coefficients in a test relation
vanish. In the main coordinates the base columns are
\(((1-u_j v_i)E_i,E_i)\), which pivot in the first coordinate. Let
\(T_0\) on \(Z\) be diagonal in the \(E_i\) basis with entries \(v_i\).
Then \(T_0\varphi_k=\varphi_{k+1}\) with index taken modulo \(e\).
After the \(e\) base pivots the last coordinate for an extra label
has normalized vector
\[
  w_k\varphi_k-(1-u_jT_0)^{-1}\varphi_k .
\]
The sign choice simply negates every extra coefficient relative to
the fixed manuscript. The inverse exists by the stated finite
exclusion on \(u\). A relation with the radial copies therefore
gives, in every column, an equality with its test coefficients of the form
\[
 v(j)=\sum_{k\in I}
       \bigl[(1-u_jT_0)^{-1}\varphi_k-w_k\varphi_k\bigr]z_{k,j},
 \quad
 v(j)=\sum_{h\in F}\zeta^{h j}a_h,\quad a_h\in Z.
\]
Here coefficients for the extra direction can absorb the nonzero
\(\rho_j\) of that column; no separate rescaling of one component of
a physical radial is required. The assertion of vanishing below is
about this equality including all the individual \(z_{k,j}\), not
merely about disjointness of two spans. In particular, uniqueness
for the extra coefficients is an outcome of MF8, not used to
derive the equality.

**MF8 (cyclic scalar recurrence, precisely the required handoff).**
Use the Fourier basis \(\varphi_k\) in \(Z\) (Vandermonde on distinct
\(v_i\)), and use \(\zeta^{hj}\) in the column index \(j\). If \(h_k(j)\)
are the coefficients of
\((1-u_jT_0)^{-1}\sum_{k\in I}z_{k,j}\varphi_k\), the two relations are
\[
 h_k(j)=u_j h_{k-1}(j)+z_{k,j},\qquad
 v_k(j)=h_k(j)-w_k z_{k,j},
\]
where \(z_{k,j}=0\) for \(k\notin I\) and the term with \(w_k\) is then
omitted. In column-frequency coordinates each \(\widehat v_k(i)\)
is supported in \(i\in F\), and multiplication by \(u_j\) sends
frequency \(i-1\) to \(i\) with coefficient \(u\). Thus the scalar
recurrence follows each finite cycle of \((k,i)\mapsto(k+1,i+1)\)
in \(\mathbb Z/e\times\mathbb Z/b\).

For completeness, the exact sublemma needed here is as follows.
At a site outside \(I\) it propagates \(h=u h_-\), and if also
\(i\notin F\) then \(h=h_-=0\). At a site in \(I\) but outside \(F\)
the equation is \((1-w_k)h+w_k u h_-=0\), again invertible
propagation. Only at a site in \(I\times F\) is a new free value
possible. The sites outside both sets are sinks; those in both
are sources. In a window of \(N\) successive sites, the number of
sources minus sinks equals \(\#I+\#F-N\), and is at most one:
the visits to \(I\) correspond to integers \(\ell\) in
\([sJ/e,s(J+N)/e)\) for an integer starting index \(J\), using the
periodic extension of the floor formula; likewise for \(F\).
Thus the bound is \(\lceil Ns/e\rceil+\lceil Nd/b\rceil-N\le1\),
since \(s/e+d/b\le1\).
Between consecutive sources, including across cycle wrap, a sink
must occur (count the window containing both endpoints). An isolated
source in a cycle is treated by taking its next periodic visit.
The sink forces its predecessor zero and hence, by invertible
backward propagation on the intervening regular sites, kills the
previous source. The regular values on each segment are then zero,
as are all sinks. A source-free cycle with a sink is killed the same
way; if it has no sink, its monodromy is a fixed nonzero constant
times \(u^m\) with \(m>0\), because \(w_k\) does not depend on \(u\)
in this main conic branch. Exclude its finitely many roots of
monodromy equal to one. There are only finitely many cycles and
previous inverse exclusions, so this is compatible with \(u\ne0\).

It follows that \(h=0\), hence \(z=0\) and \(v=0\).
The distinct-frequency Vandermonde basis then gives \(a_h=0\) for
every radial frequency. Back-substitution into each column kills
the base and ordinary coefficients. This proves independence of
the **entire** projected enlarged list, including all the virtual
tests and all \(e\) copies of each added true radial.

## MF9–MF10. Delete the tests, prune to exact rank, and supply the open

**MF9 (deletion is raw independence, not a new quotient claim).**
Before quotienting, all \(e\) copies of the baseline radial basis are
independent, and MF8 proves independence of the added radial copies
and real arm columns modulo this baseline. Delete every virtual test;
each retained normalized arm is a nonzero multiple of a genuine
direction \(x_\ell\otimes f_j\otimes z_\ell\) with \(j\ne j_\ell\).
The total number of true radials is
\[
 (a-q-1)b+d=ab-qb-\lceil sb/e\rceil
          =ab-\lceil tb/e\rceil\ge r
\]
by the original integer budget. Keep all \(t\) selected pairs and
delete only surplus unselected pair radials, together with their
code-coordinate copies. This is always possible since \(t\le r\).
Independence persists because the final raw list is a sublist of an
independent list (up to nonzero rescaling), without comparing
arbitrary choices of quotient bases or relying on virtual columns.
The pruned marked radials are independent, so the final quotient
dimension is exactly \(ab-r\).

**MF10 (genuine principal open and smaller loads).** The independent
final coordinates are those of MF2 with the actual \(r\) pairs. At
the witness every selected second factor is exactly \(f_{j_\ell}\),
so the chart coordinates are nonzero. Choose a nonzero maximal
determinant of this final raw matrix and multiply by the chart
coordinates. Its nonvanishing is a nonempty principal open on
the unrestricted common pairs and codes, certifying the stated
injectivity after projecting by the actual radials. For a smaller
specified load discard only selected arm columns, not radials;
unused code coordinates no longer occur in the relevant matrix.
The same conclusion applies by relabeling to any prescribed selected
subset of labels.

**Boundary.** This reconstructs the single-batch main conic branch,
including the integral special case and the precise geometry of
virtual deletion. It does not substitute \(a\ge2q+3\) for the short
branch's actual assumptions, assume separately generic contact
planes, or show that per-batch witness configurations are identical.
The separate batch-gluing step must put the nonzero minors on the
same pair variables and support the codes on disjoint third-coordinate
subspaces. The corrected capacity estimate supplies that allocation;
it cannot replace any of the one-batch rank proof above.
