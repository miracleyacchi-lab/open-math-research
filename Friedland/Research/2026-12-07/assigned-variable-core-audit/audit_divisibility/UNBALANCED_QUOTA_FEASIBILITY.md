# Exact elimination of unbalanced scalar quotas

2026-12-07 JST. Arithmetic theorem conditional on the separately audited
geometric multiple-owner core and independent block-ownership theorem.
This note proves no additional generic-transversality assertion.
Its purpose is to replace quota heuristics by a necessary-and-sufficient
finite integer criterion for a specified sufficient construction.

## 1. Geometric inputs and notation

Let \(s,m\) be integers with \(s\geq3\), \(m\geq2s\).
Put \(a=2s\), \(d=s-1\), and
\(r=\lceil sm^2/(m+d)\rceil\).
For any admissible \(1\leq h\leq d\), put

\[
W=m-h,\quad k=r-sW,\quad e=d-h,\quad Q=h^2-k,
\qquad 1\leq k\leq h^2.
\]

Fix an integer \(B\geq2\), and independently choose \(q_0,q_1\geq0\)
blocks of width \(B\) assigned to scalar directions 0 and 1.
The filler width is
\(F=W-B(q_0+q_1)\), required to be zero or at least 2.
Assume

\[
U=Q-eF\geq0,\quad
L=\min\{h,k,\lfloor(d-2e)/2\rfloor\}\geq1.
\]

If \(U=0\), the common radial and filler equations already kill the entire
core; the invertible pure-strip solve then forces the strip variables to
zero. Thus this boundary case is geometrically valid and already gives full
tangent span. The formulas below also include it, with zero residuals.

All pairs are active in every non-filler block. If pair \(i\) owns
\(\ell_{ib}\leq L\) mixed labels in block \(b\), that block supplies
\((2e+2\ell_{ib})B\) scalar constraints. Per block,
\(\sum_i\ell_{ib}\leq k\).
The core owner counts \(z_i\geq0\) obey \(\sum_i z_i\leq k\).

For convenience define

\[
X_j=U-2eBq_j,\quad V_j=q_jL,\quad K_j=q_jk,\qquad j=0,1.
\]

The scalar quota is \(T_{ij}=\sum_{b\text{ of type }j}\ell_{ib}\).
Then

\[
0\leq T_{ij}\leq V_j,\quad \sum_iT_{ij}\leq K_j,\qquad
R_{ij}=[X_j-2BT_{ij}]_+.
\]

The geometric input supplies the pair-corank bound

\[
c_i=\max\{0,\ R_{i0}+R_{i1}-M_{z_i},\
R_{i0}-J_{z_i},\ R_{i1}-J_{z_i}\},
\]

where

\[
J_z=
\begin{cases}
\min\{U,z(2h-z-1)\},&0\leq z\leq h,\\
U,&z>h,
\end{cases}
\]

and

\[
M_0=0,\quad M_1=\min\{U,2h-2\},\quad
M_z=\min\{2U,2z(h-1)\}\quad(z\geq2).
\]

These formulas have \(0\leq J_z\leq M_z\).
The total generic corank is at most \(\sum_i c_i\), conditional on the
geometric input. The arithmetic below works for any nonnegative \(J_z,M_z\)
with \(J_z\leq M_z\), not just these particular formulas.

## 2. Pairwise quotas become three linear lower bounds

For a proposed integer pair-cap \(b\geq0\), define

\[
\ell_j(z,b)=
\max\left\{0,\left\lceil\frac{X_j-J_z-b}{2B}\right\rceil\right\},
\]

\[
\ell_\Sigma(z,b)=
\max\left\{0,\left\lceil
\frac{X_0+X_1-M_z-b}{2B}\right\rceil\right\},
\qquad
D(z,b)=\max\{\ell_\Sigma,\ell_0+\ell_1\}.
\]

Then \(c_i\leq b\) is equivalent to

\[
T_{i0}\geq\ell_0,\quad T_{i1}\geq\ell_1,\quad
T_{i0}+T_{i1}\geq\ell_\Sigma.
\]

Proof: the individual conditions are \(R_{ij}\leq J_z+b\).
The remaining condition is \(R_{i0}+R_{i1}\leq M_z+b\).
For arbitrary real \(u,v\),

\[
[u]_++[v]_+=\max\{0,u,v,u+v\}.
\]

Because \(J_z\leq M_z\), the first two conditions already control the
individual \(u,v\) terms of this maximum; only the sum condition remains.
Taking integer ceilings gives the displayed inequalities.

A type \((z,b)\) is locally feasible exactly when

\[
\ell_0\leq V_0,\quad \ell_1\leq V_1,\quad D\leq V_0+V_1.
\]

For such a type set

\[
A_0(z,b)=\max\{\ell_0,D-V_1\},\qquad
A_1(z,b)=\max\{\ell_1,D-V_0\}.
\]

One can restrict to \(T_{i0}+T_{i1}=D\) without loss: whenever the sum is
larger, reduce a coordinate above its individual lower bound until the
sum reaches \(D\). Resource consumption decreases and feasibility remains.
All possibilities on this minimal sum are

\[
T_{i0}\in[A_0,D-A_1]\cap\mathbb Z,\qquad
T_{i1}=D-T_{i0}.
\]

The interval is nonempty by local feasibility.

## 3. Exact global feasibility theorem

Fix \(s\) proposed types \((z_i,b_i)\). Write \(D_i,A_{i0},A_{i1}\)
for the quantities above. There is an actual integer quota assignment
with \(c_i\leq b_i\) and all block-capacity constraints if and only if
every type is locally feasible and

\[
\boxed{
\begin{aligned}
\sum_i z_i&\leq k,\\
\sum_i A_{i0}&\leq K_0,\\
\sum_i A_{i1}&\leq K_1,\\
\sum_i D_i&\leq K_0+K_1.
\end{aligned}}
\]

Necessity follows from the individual intervals and total demand.
For sufficiency, the possible sums of \(T_{i0}\) form every integer in

\[
\left[\sum_iA_{i0},\
\sum_iD_i-\sum_iA_{i1}\right].
\]

Choose a sum also in
\([\sum_iD_i-K_1,K_0]\). These two intervals intersect exactly when the
three displayed head-budget inequalities hold.
Start each \(T_{i0}\) at \(A_{i0}\) and distribute the remaining required
sum along its interval capacities; set \(T_{i1}=D_i-T_{i0}\).
This is an explicit construction using integer additions.

Finally realize each scalar direction's quotas in its blocks. If \(q_j=0\),
all its quotas are zero. Otherwise concatenate \(T_{1j},\ldots,T_{sj}\)
tokens in pair order and distribute successive tokens cyclically across
the \(q_j\) blocks. Pair \(i\) appears at most
\(\lceil T_{ij}/q_j\rceil\leq L\) times per block, while each block contains
at most \(\lceil\sum_iT_{ij}/q_j\rceil\leq k\) tokens.
The geometric independent-ownership theorem realizes these count vectors.
No matching hypothesis or independently assignable residual subspaces are
added at this arithmetic step.

## 4. An exact finite optimization, with explicit limits

All pairs have the same parameter data, so only the histogram of types
matters. Let \(n_{z,b}\) be the number of pairs of locally feasible type
\((z,b)\), where \(0\leq z\leq k\) and \(0\leq b\leq2U\).
The exact minimum of this particular corank-cap menu is the integer program

\[
\min \sum_{z,b} b\,n_{z,b}
\]

subject to nonnegative integer \(n_{z,b}\) and

\[
\begin{aligned}
\sum n_{z,b}&=s,&
\sum z n_{z,b}&\leq k,\\
\sum A_0(z,b)n_{z,b}&\leq K_0,&
\sum A_1(z,b)n_{z,b}&\leq K_1,\\
\sum D(z,b)n_{z,b}&\leq K_0+K_1.
\end{aligned}
\]

The finite cap range suffices since every local corank bound is at most
\(2U\). One may enumerate these finitely many histograms or use an exact
integer optimization algorithm; no assertion of a polynomial-time bound
is made. For direct zero, only the \(b=0\) types are needed.
For this finite enumeration, take \(2\leq B\leq W\) when \(q_0+q_1>0\).
When \(q_0=q_1=0\), use the canonical value \(B=2\), since \(B\) otherwise
has no effect and would merely introduce unbounded redundant descriptions.
Repeating over the finitely many admissible \(h,B,q_0,q_1\) is an exact
existence decision for this menu. It is not a necessary condition for
generic full tangent rank.

If the optimum is \(C\), then \(\delta_{\rm generic}\leq C\), conditional
on the geometric input. Combining the independently audited divisor
\(G=\operatorname{lcm}(\gcd(r,2s),\gcd(r,m))\) yields full tangent rank
whenever \(C<G\). A positive optimum does not establish a defect.

### A constant-size sufficient criterion for balanced core counts

Write \(k=sz+\kappa\), \(0\leq\kappa<s\).
Assign \(z\) core labels to \(s-\kappa\) pairs and \(z+1\) to the others.
These counts always use exactly \(k\) labels and are at most \(h\), because
\(k\leq h^2<sh\). Choose two bounds \(b_-,b_+\geq0\) for the two types.
Once the two types are locally feasible, the criterion becomes just

\[
\begin{aligned}
(s-\kappa)A_j(z,b_-)+\kappa A_j(z+1,b_+)&\leq q_jk
&& (j=0,1),\\
(s-\kappa)D(z,b_-)+\kappa D(z+1,b_+)&\leq(q_0+q_1)k.
\end{aligned}
\]

It certifies
\(\delta_{\rm generic}\leq(s-\kappa)b_-+\kappa b_+\).
In particular, putting both bounds to zero gives a sufficient full-span
test for arbitrary admissible \(a,m,h,B,q_0,q_1\) using only two local
computations and three aggregate inequalities. Balanced core counts are
not asserted to optimize the full integer program; ceiling effects can
make a different histogram better.

## 5. Why varying the core changes the arithmetic substantially

At the maximal core \(h=d=s-1\), one has \(e=0\) and the exact identities

\[
W=m-d,\qquad
k=\left\lceil\frac{s d^2}{m+d}\right\rceil,\qquad Q=d^2-k.
\]

Thus the core can contain many more than \(r\bmod s\) mixed labels.
The expected-rank surplus is

\[
r(a+2m-2)-am^2
=2\bigl(k(m+d)-sd^2\bigr).
\]

For a perfect format, when all \(k\) core labels are used and the local
core capacities are unsaturated, exact total scalar head demand is

\[
\sum_i\bigl(Q-z_i(d-1)\bigr)=kW.
\]

This identity explains both the relevance of independent scalar quotas and
the absence of spare total capacity in the perfect case. For example,
with \(z_i=0\), \(e=0\) and odd \(Q\), a scalar residual
\([Q-2BT_{ij}]_+\) cannot be exactly zero without oversupplying at least one
constraint. At perfect capacity such rounding losses need compensation
from a different core choice, block menu, or the generic divisor; one
cannot infer that a fractional allocation automatically rounds to a full
certificate. The exact criterion in Sections 2--4 detects these issues.

This note supplies a general finite reduction for every admissible even
format, rather than a claim that its feasibility has been proved for every
format. Arbitrary odd axes and all even formats failing the criterion remain
outside its conclusion.
