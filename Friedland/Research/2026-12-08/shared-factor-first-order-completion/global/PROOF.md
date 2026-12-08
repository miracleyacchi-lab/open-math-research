# One mixed label: small actual images and the precise remaining conditions

2026-12-08 JST. This note isolates the case of one mixed label in the
[canonical largest-axis allocation](../../uniform-core-and-global-closure/global/PROOF.md).
It proves the small-residual arithmetic, applies the actual
[low-own-count half-arm theorem](../local/PROOF.md), and gives exact
finite-dimensional completion criteria. It does **not** prove those
criteria for every actual configuration, or prove the Friedland
conjecture. In particular, independent local image ranks are not used as
independence of different blocks' images.

## 1. All positive pair residuals have dimension at most three

Keep the canonical notation

\[
3\le a\le b\le c\le(a-1)(b-1),\quad
D=a+b+c-2,\quad r=\lceil abc/D\rceil,
\]
\[
L=a+b-2,\quad H=ab-r,\quad \sigma=rD-abc,\quad
r=cq+R,\quad 0\le R<c.
\tag{1}
\]

The split axis has dimension \(c\). There are \(p\) plane blocks,
where \(c=2p+3\eta\), \(\eta\in\{0,1\}\), and possibly one
triple block. The own counts are \(t=2q+\varepsilon\) on every plane
and \(3q\) on the triple, where \(\varepsilon=\lfloor2R/c\rfloor\).
The mixed count is \(k=R-p\varepsilon\). Assume throughout that
\(k=1\). The retained allocation theorem gives \(q\ge1\),
\(a\ge2q+1\), and \(2\le t\le a-1\).

### Even split axis

When \(c=2p\), we have \(r=pt+1\). Put

\[
d_0=2H-Lt=2ab-tD-2.
\]

The identity \(cH=rL-\sigma\) gives

\[
\sigma=L-pd_0.
\tag{2}
\]

If \(d_0\le0\), the baseline already has zero conormal. If
\(d_0>0\), every plane has residual dimension \(d=d_0\), and

\[
pd\le L,\qquad
d\le \frac Lp\le\frac{2b-2}{b/2}<4.
\]

Consequently

\[
\boxed{d\in\{1,2,3\},\qquad \delta=pd\le L.}
\tag{3}
\]

If \(t\) is even, then \(d_0\) is even, so the only positive case
is \(d=2\). Thus \(d=1\) or \(3\) forces \(t\) odd, and also
\(L\) odd. In particular \(d=3\) implies \(t\ge3\), \(a\ge4\).
In every case \(d\le a-1\).

### Odd split axis

When \(c=2p+3\), the upper-half case \(\varepsilon=1\) would give
\(k\ge2\). Thus \(\varepsilon=0\), \(R=1\), and \(r=cq+1\).
Set

\[
h=H-qL=ab-qD-1.
\]

Now \(\sigma=L-ch\). If \(h\le0\), every block has zero
residual. If \(h>0\), then \(ch\le L\le2b-2<2c\), so \(h=1\).
The complete positive-residual case is therefore

\[
\boxed{ab=qD+2,\quad \delta=c\le L,\quad
\dim K_i=2\text{ on each plane},\quad \dim K_{\rm tr}=3.}
\tag{4}
\]

This arithmetic slice already appears in the retained
[full-mark common-pencil analysis](../../../2026-12-06/full-mark-common-pencil/PROOF.md).
Equation (4) is not a new solution of its remaining joint-differential
problem. No triple-promotion injectivity is inferred merely from its
three-dimensional baseline residual.

## 2. Every actual pair image is in the graph range

Write the two unsplit spaces as \(U,V\), with dimensions \(a,b\),
and let \((y_0,z_0)\) be the shared mixed pair. The common receiver is

\[
W=y_0^\perp\oplus z_0^\perp,\qquad \dim W=L.
\]

For a pair block \(P_i\) and its actual conormal \(K_i\), write

\[
M_i(x)F=\bigl(F(x,-,z_0),F(x,y_0,-)\bigr),
\qquad x\in P_i.
\tag{5}
\]

All \(r\) first arms have already been counted, so the outputs lie
in the displayed annihilators. The local external count is \(E=r-t\),
including the shared label. Thus the low-own theorem applies with
\(2\le t<a\le b\). Its baseline expression is

\[
2ab-t(a+b)-2(r-t)=2H-Lt.
\]

By (3) or (4), the pair residual \(d_i\) satisfies
\(1\le d_i\le a-1\). On the simultaneous actual-factor open, for
generic mixed components \(x_i\), each image
\(M_i(x_i)K_i\) has dimension \(d_i\), and its projections to
both summands of \(W\) are injective. Hence it is the graph of an
isomorphism between its two actual projected subspaces.

The same long pairs occur in every \(K_i\) and in (5). Their image
graphs are therefore not freely prescribed. The exact formula (16) in
the low-own theorem retains these correlations. Simultaneous local rank
opens do not imply that the graphs have direct sum in \(W\).

## 3. Residual lines: an exact actual Hall condition

Suppose \(c\) is even and \(d=1\). Fix actual long pairs and own
first factors on the baseline-rank open. Choose a nonzero generator
\(F_i\) of each line \(K_i\), and define the actual linear space

\[
S_i=\{M_i(x)F_i:x\in P_i\}\subset W.
\tag{6}
\]

It has dimension at most two. Its definition is unchanged by rescaling
\(F_i\), and every vector of \(S_i\) is attained by an actual
mixed first component. The components in distinct \(P_i\)'s vary
independently. Therefore the mixed map is injective for some components
if and only if

\[
\boxed{\dim\sum_{i\in I}S_i\ge |I|
\quad\text{for every }I\subseteq\{1,\ldots,p\}.}
\tag{7}
\]

More precisely, its maximum rank as only these mixed first components
vary is

\[
\boxed{\max_x\operatorname{rank}\Phi
=\min_{I\subseteq\{1,\ldots,p\}}
\left(p-|I|+\dim\sum_{i\in I}S_i\right).}
\tag{8}
\]

Both statements retain all actual factor-sharing conditions. Generic
mixed first components attain this maximum, since maximal rank is a
nonempty minor open. If desired they can all be required nonzero by
intersecting that open with the nonzero-component open.

For completeness, the independent-representative argument proving
(7) is elementary. Necessity is immediate. For sufficiency, induct on
the number of spaces. If a nonempty proper subset \(I\) is tight,
choose independent representatives inside its sum by induction and
pass to the quotient by that sum. For any subset \(J\) of the
remaining indices, the quotient dimension is at least \(|J|\) by
the inequality for \(I\cup J\). Induction in the quotient completes
the representatives. If there is no proper tight subset, choose any
nonzero representative from the final space and quotient by its line.
Every nonempty subset of the remaining spaces had at least one extra
dimension, so induction applies again.

For (8), put
\(e=\max_I(|I|-\dim\sum_{i\in I}S_i)\ge0\). Every choice has
rank at most \(p-e\). Add an auxiliary \(e\)-dimensional space
\(T\) and replace each \(S_i\) by \(S_i\oplus T\). These spaces
satisfy (7). Project their independent representatives back to \(W\):
the resulting actual representatives have rank at least \(p-e\),
which proves equality.

### For generic identical blocks, one aggregate rank suffices

The \(p\) plane blocks have identical profiles. Permuting the blocks
and their own labels is an automorphism of the common actual-factor
parameter space, fixing the distinguished shared label. Hence the
generic value of \(\dim\sum_{i\in I}S_i\) depends only on
\(m=|I|\); call it \(f(m)\). Intersect the finitely many subset-rank
opens, so that all these generic values hold at the same actual tuple.
Submodularity of dimensions at that tuple gives

\[
2f(m)\ge f(m-1)+f(m+1),\qquad f(0)=0.
\]

Thus \(f(m)-m\) is a concave sequence, whose minimum on
\(0,\ldots,p\) occurs at an endpoint. Formula (8) becomes

\[
\boxed{\operatorname{rank}_{\rm gen}\Phi
=\min(p,\rho),\qquad
\rho=\operatorname{rank}_{\rm gen}
\bigl[M_i(e_{i0})F_i\ \ M_i(e_{i1})F_i\bigr]_{i=1}^p.}
\tag{8a}
\]

The bracket denotes the one actual \(L\)-by-\(2p\) aggregate
gradient matrix, in any bases of the planes. Its column space is
\(\sum_iS_i\). Consequently generic completion in this residual-line
case is equivalent to the single inequality \(\rho\ge p\).
That inequality remains unproved in general. Equation (8a) uses
exchange symmetry on the actual parameter space, not independence of
the block images. It is a generic statement; the pointwise criterion
for an arbitrary fixed tuple is still (7). In particular the block
permutations need not preserve an arbitrarily fixed tuple of all the
long pairs, so this symmetry cannot be invoked on that fixed fiber.

### Allowing the own slopes to vary does not remove the missing condition

Fix generic common long pairs for which the baseline-rank open in the
own first factors is nonempty for each block. Such long pairs form a
nonempty open: a nonzero actual minor has a coefficient, as a polynomial
in the own first factors, that is a nonzero polynomial in the long pairs.
The own first factors of different blocks are independent parameters.
Refine their rank opens to require pairwise distinct nonzero projective
directions. This loses no attainable maximal rank, since any additional
nonzero rank minor open intersects this dense open.

Let \(\mathcal T_i\subset W\) be the linear span of all vectors in
(6) attained as the own first factors of block \(i\) range over that
open. Existence of an injective mixed map, allowing both these own first
factors and the mixed first components to vary, is equivalent to

\[
\dim\sum_{i\in I}\mathcal T_i\ge |I|
\quad\text{for every }I.
\tag{9}
\]

Indeed (7) supplies independent representatives from the spans if
(9) holds. Expand them as finite linear combinations of actual attainable
vectors. Multilinearity of a nonzero minor shows that some choice of one
actual attainable vector per block is still independent. Each block's
choice uses only its own first factors and mixed component, so these
choices coexist with the fixed common long pairs. Necessity is direct.

This is a genuine separation of the available own-factor parameters;
it is not a proof of (9). The stronger sufficient claim
\(\mathcal T_i=W\) has not been proved in the general range.
It is in fact false when \(t=3\): any two triples of distinct
projective directions in a plane are related by a projective linear
change of coordinates. That change transports \(K_i\) and only
reparametrizes the freely varying \(x\) in (6). Thus \(S_i\) is
unchanged and \(\mathcal T_i=S_i\), of dimension at most two.
For \(d=1\), the case \(q\ge2\) has odd \(t\ge5\); its own
cross-ratio parameters are genuine, but their existence alone does not
establish (9).

## 4. Residual dimensions two and three: the exact coupled coefficients

For fixed actual factors, choose a basis \(F_{i1},\ldots,F_{id_i}\)
of each \(K_i\). In a pair block choose a basis \(e_{i0},e_{i1}\)
and put \(v_{ijs}=M_i(e_{is})F_{ij}\in W\). The top exterior
product of its actual image columns is

\[
\begin{aligned}
\Omega_i(\alpha_i,\beta_i)
&=\bigwedge_{j=1}^{d_i}(\alpha_i v_{ij0}+\beta_i v_{ij1})\\
&=\sum_{h=0}^{d_i}\alpha_i^{d_i-h}\beta_i^h\Omega_{ih}
\quad\in\bigwedge^{d_i}W.
\end{aligned}
\tag{10}
\]

Thus a pair contributes at most \(d_i+1\le4\) coefficient vectors.
If present, the three-dimensional residual of the triple contributes
the analogous homogeneous cubic in its three first coordinates, hence
at most ten coefficient vectors. This assertion does not require that
its cubic be nonzero.

Because the first coordinates in distinct blocks are independent,
the full actual map is injective for some components if and only if

\[
\boxed{\text{some exterior product of one coefficient from each
block in (10), including the triple if present, is nonzero}.}
\tag{11}
\]

To prove this, the exterior product of all actual image columns is
\(\bigwedge_i\Omega_i\), with degree \(d_i\) in the coordinates
of block \(i\). Different tuples of local monomials give different
global monomials, whose coefficients are exactly the exterior products
in (11). Over \(\mathbb C\) the resulting polynomial is nonzero if
and only if it is nonzero at some actual tuple. Its nonvanishing is
equivalent to independence of all \(\delta\) columns.

The coefficients \(\Omega_{ih}\) themselves contain the sums and
possible cancellations produced by the **same** \(\alpha_i,\beta_i\)
in all columns. One cannot replace them by independent choices of a
first component for each basis vector of \(K_i\). For \(d_i=1\),
(11) reduces to (7). For \(d_i=2,3\), neither the individual image
ranks nor ordinary independent representatives from their total linear
spans prove (11).

## 5. The two distinct \(q=1\) branches

When \(q=1\) and \(\varepsilon=0\), we have \(r=c+1\).
Writing \(S=(a-1)(b-1)\), the budget identity becomes

\[
\sigma=L-c(S-c).
\]

Since \(c\ge b\) and \(L<2b\), one has \(S-c\le1\).
If \(S-c=1\), then \(c\le L\), equivalently
\((a-2)(b-2)\le2\). Ordered dimensions give only \((3,3,3)\)
and \((3,4,5)\). Otherwise \(c=S\). This is the basis-normalization
branch of the retained global note.

There is also the even-\(c\) branch \(q=1\), \(\varepsilon=1\),
with \(t=3\) and \(r=3c/2+1\). It must not be discarded using
the preceding argument. For a positive residual, (3) gives \(c\le2L\)
and

\[
2ab=3(c+L)+d+2\le9L+5.
\tag{12}
\]

If \(a\ge5\), this implies
\((2a-9)b\le9a-13\), hence
\(5\le a\le8\) and \(b\le32,13,10,8\) for those four values
of \(a\), respectively. This part is a finite set of formats, not
a completed set of determinant proofs. The \(a=4\) branch is not
finite: for example \((4,6h+3,10h+2)\), \(h\ge1\), has
\(r=15h+4\), \(k=1\), and \(d=1\).

## 6. Exact status

The arithmetic, individual actual graph ranks, independent-representative
criteria (7)--(9), their generic aggregate-rank reduction (8a), and
exterior criterion (11) are proved above. The general subset inequalities
for the actual spaces \(S_i\) or \(\mathcal T_i\), equivalently
\(\rho\ge p\) in the generic residual-line case, and the general
nonvanishing in (11), remain unproved. No choice of independent generic
image subspaces is substituted for them. No new all-format completion,
counterexample to the conjecture, or universal \(k=1\) completion theorem
is claimed.
