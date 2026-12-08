# All-odd maximal-reserve detectors from exact overflow and projective incidence

2026-12-08. Mathematical continuation of the fixed coefficient-one bundle,
commit `cb275af8a8bc692a29bf5c27ad74dc0edabb6903`.

This note proves actual width-two-head detectors for every odd first
dimension `a>=9` with reserve `rho=(a-3)/2`.  It does not treat the original
parent as solved.  The final global width consequences require the separate
common-core arithmetic and the already established Borel and cross-head
reconstruction arguments.

## 1. Precise statement and dependencies

Put

\[
a=2s+1\ge9,\quad \rho=s-1,\quad j=s\bmod4\in\{0,1,2,3\},
\quad k=(3s+j)/4,\quad \gamma=4k-a=\rho+j.
\tag{1}
\]

Use the old `nu=1` head model with common core width `h=s`, one star
coordinate and `s-1` reserved coordinates in both long factors.  All mixed
long factors equal the star.  The k mixed first factors lie in the common
annihilator of a rho-dimensional first reserve.

**Theorem.** For every product-chain lower ideal I of rho cells in the
three reserve factors, there are actual mixed first factors and actual pure
head factors for which the homogeneous strip map is injective and the
induced map on the entire coordinate plane indexed by I has rank rho.
Each determinant is nonzero on the same fixed-support parameter family.
Consequently finitely many such detector opens can share one mixed tuple.

Dependencies from the pinned bundle:

* `sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`, Sections 2 and 5: the literal
  radial and mixed equations, including both core-tail correction terms.
* `interpolation/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md`, Sections 1–3:
  the homogeneous strip solution and exact first-two-overflow formula.
* `core/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`, Sections 2–3 and 6:
  efficient ordinary groups, hierarchical scaling below the actual degree
  cutoff, and transport to a common fixed-support parameter family.

No independent Schur coefficients are prescribed here.  The new matrices
are obtained from the same actual radial elimination as those sources.

## 2. The literal reduced equations

At distinct nonzero nodes t_i with distinct squares, set D=diag(t_i), use
head slopes t_i and t_i^2 and old monomial tails

\[
Y=(t^{s+1},\ldots,t^{2s-1};t^3),\qquad
Z=(t^3,\ldots,t^{s+1};t).
\]

After writing `p_i(star)=t_i^3 v_i`, the homogeneous mixed matrix is

\[
H_X=\begin{bmatrix}XD^3\\XD^4\\X\\XD^2\end{bmatrix}.
\tag{2}
\]

If a reserved tensor has first covector alpha and its actual radial
response is f=(f_i), its extra column is

\[
Q_f(\alpha)=
\begin{bmatrix}0\\0\\X\operatorname{diag}(f)\alpha\\
XD^2\operatorname{diag}(f)\alpha\end{bmatrix}.
\tag{3}
\]

Both core-tail corrections vanish in this specialization because both
reserved long covectors annihilate every star mark.  This is a checked
vanishing for these tensors; no correction has been removed from the
general equations.

For a lower ideal I, its last-two-index projection J is Ferrers.  If its
row lengths are lambda_b and e_b is the sum of prior row lengths, assign
Y power `s+1+e_b` and Z power `4+l`.  On J, `d=e_b+l` runs once through
`0,...,|J|-1`.  Below overflow the column is a positive nonzero scalar
multiple of `Q_(t^(s+d))(alpha_i)`.

At rho=s-1, only the following cases exceed the old cutoff:

1. `|J|=rho`: every cell has first index zero, and the last two projected
   columns overflow.
2. `|J|=rho-1`: exactly one extra cell has first index one, necessarily
   over the origin; only the last projected column overflows.

If `|J|<=rho-2=s-3`, the prior scaling proof applies without change:
its actual degree condition is `s>=|J|+3`.  The former convenient
sufficient bound `s>=rho+3` is not needed when J is smaller.  Select
rho detector rows from the available gamma rows, with at most each
group's capacity one or three.  The ordinary group existence condition
`5gamma<=3a` holds for (1): it is `5j<=s+8`, including s=7,j=3 at equality.
The reserve dimension can be imposed because `a-k>=rho`.

There is just one tail-list exception: the pure C-axis of rho cells.
For it assign its one Y slot power s+2 and all C slots powers
`3,...,s+1`.  Its degrees still run through `s+3,...,2s+1`, and all the
response coefficients are positive.  No additional overflow is introduced.

## 3. Nodes that simplify both overflow columns in every parity

Let t_1,...,t_a be all complex roots of

\[
q_a(T)=T^a+T-1.
\tag{4}
\]

They are nonzero.  They are distinct: a common root of q_a and its
derivative would satisfy `T=a/(a-1)>0`, where the derivative is positive.
Their squares are distinct, since `q_a(T)+q_a(-T)=-2` for odd a.

Let E_r be the elementary symmetric functions of all a nodes.  Here

\[
E_{a-1}=E_a=1,\qquad E_r=0\quad(1\le r<a-1).
\tag{5}
\]

The pinned actual-overflow formula has

\[
A(T)=E_{a-1}+(-1)^{s-1}
  \sum_{\substack{0\le r\le s-1\\r\equiv s-1\ (2)}}E_rT^{a-1-r},
\]

\[
B(T)=-E_a+(-1)^s
  \sum_{\substack{0\le r\le s\\r\equiv s\ (2)}}E_rT^{a-r}.
\]

Thus A=1 when s is even and A=1+T^(a-1) when s is odd; B=T^a-1
when s is even and B=-1 when s is odd.  At a root of (4), `T^a=1-T`.
Writing c,c'>0 for the actual positive coefficients of the final two
projected columns, their response vectors, after the common `T^-3`
factor from the starred relation, are exactly

\[
f_-=(c-\mathbf1_{s\text{ odd}})T^{a-4}-T^{-3},
\qquad f_+=c'T^{a-3}.
\tag{6}
\]

These are evaluated at all the t_i.  Equation (6) includes the quotient
correction in polynomial division by the other-node interpolation
polynomial.  It is not a substitution into the formal low-degree functional.

Define the rho-dimensional candidate response space F as the span of

\[
T^s,T^{s+1},\ldots,T^{a-5},\quad
dT^{a-4}-T^{-3},\quad T^{a-3},
\qquad d=c-\mathbf1_{s\text{ odd}}.
\tag{7}
\]

All vectors mean their evaluations at the nodes.  Multiplication by T^3
and reduction modulo q_a replace this list by polynomials of degree less
than a:

\[
T^{s+3},\ldots,T^{a-2},\quad dT^{a-1}-1,\quad 1-T.
\tag{8}
\]

The list is independent even when d=0: the final two polynomials have
independent constant/linear coefficients, or one also has its unique
degree a-1 coefficient.  More precisely, any relation first has zero
coefficient on 1-T by its T coefficient; then the coefficient on
dT^(a-1)-1 vanishes by its constant coefficient.  The monomials are
then independent.  Evaluation is injective for degree less than a.

Put

\[
U_1=\langle\mathbf1\rangle,\qquad
U_2=\langle\mathbf1,T^{s-2}\rangle.
\tag{9}
\]

We also have `F intersect U_2=0`, hence `F intersect U_1=0`: after the
same multiplication, the two additional polynomials are T^3 and T^(s+1),
distinct from each other and from every degree in (8), and the preceding
constant/linear argument still applies.

Finally `U_2 intersect D U_2=0`.  The four functions
`1,T^(s-2),T,T^(s-1)` have distinct exponents less than a because s>=4.
The same assertion for U_1 is immediate.  Consequently
`D^(-3)U_j intersect D^(-4)U_j=0` for j=1,2.

## 4. A fixed-node projective incidence lemma

This is the new simultaneous-independence argument.

Let U be either U_1 or U_2 and let ell=dim U<=2.  Let X consist of k
generic rows in U^perp.  For unknowns `(v,P) in C^a direct-sum F`, the
augmented equations (2)–(3) are

\[
XD^3v=XD^4v=X(v+P)=XD^2(v+P)=0.
\tag{10}
\]

For a nonzero projective unknown `[v,P]`, let r be the rank modulo U of
the four vectors

\[
D^3v,\quad D^4v,\quad w=v+P,\quad D^2w.
\tag{11}
\]

For fixed `[v,P]`, (10) imposes exactly kr independent linear conditions
on the ordered k rows of X.  Thus a rank-r stratum of projective unknowns
of dimension strictly below kr cannot obstruct a generic X.

* **r=4.** Its dimension is at most `a+rho-1`, which is strictly below
  `4k=a+gamma` because gamma>=rho.
* **r=2 or 3.** A dependence in (11) supplies
  `[A:B:C:E] in P^3` and lambda in U such that

  \[
  (AD^3+BD^4+C+ED^2)v=\lambda-(C+ED^2)P.
  \tag{12}
  \]

  The nonzero polynomial `AT^3+BT^4+C+ET^2` has at most four zeros
  among the distinct nodes.  For fixed projective relation, P and lambda,
  the solution fiber in v has dimension at most four.  The corresponding
  affine incidence has dimension at most `3+rho+ell+4`.  Projection
  and then projectivization bound the rank-at-most-three locus by
  `rho+ell+6 <= rho+8`.  The homogeneous zero-unknown fiber does not
  affect this bound on nonzero projective unknowns.
* **r=1.** In particular D^3v,D^4v are dependent modulo U.  A relation
  in P^1 has coefficient polynomial `T^3(A+BT)`.  Nonzero nodes imply
  at most one zero; its solution family for v has affine dimension at
  most `1+ell+1=ell+2`.  Likewise w,D^2w are dependent modulo U;
  `C+ET^2` has at most one zero among nodes with distinct squares, so
  the affine dimension of possible w is at most ell+2.  Ignoring the
  additional restriction `w-v in F` only enlarges the set.  Projectivizing
  the pair (v,w) gives dimension at most `2ell+3<=7`.
* **r=0.** Both D^3v and D^4v belong to U, forcing v=0 by Section 3.
  Then P=w belongs to F intersect U, so P=0.  There is no nonzero
  projective unknown in this stratum.

Therefore the augmented matrix is injective provided

\[
\rho+8<2k,\qquad 7<k.
\tag{13}
\]

For all odd a>=33, write s=4u+j with u>=4 and 0<=j<=3.  Then
`rho=4u+j-1`, `k=3u+j`, and (13) follows from
`2u+j>7` and `3u+j>7`.  This is a symbolic proof for all these
dimensions, with no computation or positivity requirement on the nodes.

An injective augmented matrix contains a nonzero minor of size a+rho;
its first a columns give injectivity of H_X, and its remaining rho
columns give rank rho modulo the homogeneous image.  It also forces
rank X=k: otherwise the full augmented matrix has rank at most
`4(k-1)<a+rho`, since gamma-rho=j<=3.

## 5. Both exceptional ideal types, using one actual X per ideal

If `|J|=rho`, choose alpha_0=1 and X with rows in U_1^perp.
After individual nonzero column rescalings, the whole ideal's response
space is precisely (7), with its actual value of c.  The coefficient
c' is a harmless nonzero rescaling of the last column by (6).
The incidence lemma proves the full rho-column determinant.

If `|J|=rho-1`, its rho-1 columns with first index zero use the normal
powers and f_- from (7).  Choose

\[
\alpha_0=1,\qquad \alpha_1=T^{s-2},\qquad XU_2=0.
\tag{14}
\]

The extra origin cell has response `T^s alpha_1=T^(a-3)`, exactly the
missing final vector in (7).  Thus the **same** X annihilates both first
covectors and the incidence lemma gives the entire rho-column minor at
once.  It is not a deduction from individual surjectivity of separate
maps.  The two first covectors are independent.

In either case, complete the one or two first covectors to a rho-dimensional
reserve in ker X.  This is possible because `a-k>=rho`; only the displayed
one or two covectors occur in the ideal.  A change of pure first basis
transports that reserve to the fixed abstract reserve without changing
the actual tangent-rank assertion.

## 6. Finite base dimensions 9<=a<=31

The incidence proof deliberately uses conservative dimension bounds.
The twelve smaller odd sizes are covered by exact characteristic-zero
certificates from the script `verify_all_odd_small_bases.py`.

The nodes for these finite certificates are the integer nodes `1,...,a`,
not approximate complex roots.  The script evaluates the exact pinned
general overflow formulas A,B, preserving both symmetric-coefficient
corrections.  For one-index ideals it tests every pair
`1<=c,c'<=ceil(s/2)`; for two-index ideals every
`1<=c<=ceil(s/2)`.  This is a superset of the possible positive
coefficients for all Ferrers diagrams, including the pure C-axis exception.
All normal columns are individually scaled to monomials.  In the
two-index case the last column is the actual origin response of
alpha_1=T^(s-2), and each row of X annihilates both covectors.

For each case, random integer entries of X are selected and the last one
or two coordinates are solved **rationally** to enforce these annihilator
conditions.  The same formulas are evaluated modulo the prime 1000003;
all displayed denominators are invertible.  The exact nonzero
`(a+rho)`-square minor therefore proves a nonzero rational minor in
characteristic zero.  Each certificate records its deterministic seed,
attempt, pivot row list, determinant and factor/matrix SHA256.  The script
recomputes the selected minor independently after row selection.

Results are in `ALL_ODD_SMALL_BASE_CERTIFICATES.json`.  These are finite
base cases only; the infinite range is proved in Section 4.

The executed run produced 398 nonzero minor certificates, with no failed
specialization.  In addition, `verify_literal_boundary.py` independently
solves the original radial equations at a=9,11,13,15,33,35 and forms the
four actual mixed-head equations, including both core-tail terms at the
star factors.  Its twelve one-/two-index systems all have homogeneous
rank a and augmented rank a+rho.  The closed overflow formulas are used
only to compare the solved qstar values, not to form these rank matrices.
The original-equation results are in `LITERAL_BOUNDARY_CHECKS.json`.

## 7. Common parameter space and scope

The old no-overflow detector and the new exceptional detectors all have
rho independent first reserve covectors and long star marks.  Transporting
their reserve bases puts them in the same family: the k first factors in
a fixed codimension-rho support, and both long factors in fixed star
lines.  The mixed-factor parameter space is irreducible.  The nonvanishing
of an augmented original-radial/mixed minor is open; its projection to
mixed tuples contains a nonempty open.  There are finitely many lower
ideals, so their mixed-tuple opens intersect, also with the generic
rank-k first-mark condition.

This proves the theorem of Section 1 for every odd a>=9.  The construction
has gamma=rho+j residual rows but only claims rank rho on every rho-plane.
For j>0 it does **not** assert full-gamma detectors or a generic exact
corank formula `[K-gamma*q]_+`.  The resulting Borel stack may safely use
rho independent constraints per head block, giving the sufficient bound
`[K-rho*q]_+`.  This distinction is necessary for the subsequent saturated
core arithmetic.

The root-unity-only route and its six finite witnesses are retained in
the separate exploratory script `verify_cyclic_boundary.py`; they are
superseded by the all-parity argument above and are not a dependency.
