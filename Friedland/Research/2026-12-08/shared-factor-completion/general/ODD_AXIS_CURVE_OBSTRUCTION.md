# Uniform obstruction to placing the odd first axis on a rational normal curve

2026-12-08 JST. This is a rigorous consequence of the retained
`Friedland/Research/2026-12-05/global-polynomial-module/PROOF.md`, Sections
1--2 and 6. It applies to the actual full three-arm Jacobian with shared
point factors. It does not prove or disprove the unrestricted Friedland
conjecture and does not add a previously unresolved tensor format.

## Theorem

Let

\[
a=2s+1\ge3,\qquad m\ge a,\qquad m>s(a-2),\qquad
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\qquad \ell=(s+1)m-r.
\]

Fix distinct complex numbers \(t_1,\ldots,t_r\), and choose the first
factors on the rational normal curve

\[
x_i=(1,t_i,\ldots,t_i^{a-1})\in\mathbb C^a.
\]

For arbitrary actual long factors \(y_i,z_i\in\mathbb C^m\), let

\[
\mathcal T=\sum_{i=1}^r
\left(A\otimes y_i\otimes z_i+
x_i\otimes B\otimes z_i+x_i\otimes y_i\otimes C\right).
\]

Then

\[
\boxed{\operatorname{codim}\mathcal T
\ \ge\ [\ell^2-r(a-2)]_+.}\tag{1}
\]

The first arm here allows every vector in \(A\); it is not restricted
to the tangent direction of the rational normal curve. The same bound
holds when repeated nodes or the point at infinity are allowed, and
after any invertible change of coordinates in \(A\).

In particular, for every odd \(a\ge3\),

\[
\boxed{m>2a(a-2)\quad\Longrightarrow\quad
\operatorname{codim}\mathcal T\ge
\frac{m\bigl(m-2a(a-2)\bigr)}4>0.}\tag{2}
\]

Thus no choice of the remaining actual factors can give a full Jacobian
through this specialization in the range (2).

## Proof

### 1. The exact degree regime

Put \(D=a+2m-2\). Since \(a=2s+1\),

\[
\frac{am^2}{D}>sm
\quad\Longleftrightarrow\quad
m>s(a-2).
\]

Therefore \(r>sm\). We also have

\[
r\le\left\lfloor\frac{am}{2}\right\rfloor<(s+1)m.\tag{3}
\]

For the first inequality, if \(am\) is even, \(D\ge2m\) suffices. If
\(am\) is odd, subtract twice the numerator from \((am-1)D\):

\[
(am-1)D-2am^2
=m\bigl(a(a-2)-2\bigr)-(a-2)\ge0.
\]

Indeed \(a\ge3,m\ge1\), and
\(a(a-2)-2\ge a-2\). Taking ceilings proves (3). Consequently

\[
s<r/m<s+1,
\]

and \(1\le\ell<m\).

### 2. The common polynomial-module factorization

Identify a dual tensor with an \(m\)-by-\(m\) matrix polynomial
\(H(t)\) of degree at most \(a-1=2s\). For generic actual \(y_i,z_i\)
at the same fixed nodes, the modules

\[
M_Y=\{f\in\mathbb C[t]^m:y_i^Tf(t_i)=0\ \forall i\},
\quad
M_Z=\{g\in\mathbb C[t]^m:z_i^Tg(t_i)=0\ \forall i\}
\]

have column-reduced bases with \(\ell\) columns of degree \(s\) and
\(m-\ell\) columns of degree \(s+1\). To recall why, their degree-
\(<h\) constraint matrices have generic rank \(\min(r,mh)\), witnessed
by distributing labels over coordinate vectors and using ordinary
Vandermonde evaluation. The resulting filtered dimensions determine the
balanced basis degrees; their sum is \(r\).

Annihilating the two long arms gives

\[
y_i^TH(t_i)=0,\qquad H(t_i)z_i=0.
\]

The full first arm includes the actual direction \(x'(t_i)\), so it
also imposes \(y_i^TH'(t_i)z_i=0\). These augmented conditions are
equivalent to

\[
H(t)=P(t)G(t)Q(t)^T
\]

with polynomial \(G\), where \(P,Q\) are the two reduced module
bases. At a node their determinants have simple roots. The two long
arms make the distinguished row and column divisible by \(t-t_i\),
and the derivative scalar makes their common entry divisible by
\((t-t_i)^2\). Thus \(P^{-1}HQ^{-T}\) has no finite poles. Independent
leading basis columns give the predictable weighted degree, without
cancellation between different matrix units. These are the retained
module theorem's actual-factor arguments, not assumptions that normal
spaces or equations may be chosen independently.

Since \(\deg H\le2s\), only pairs of degree-\(s\) columns can appear,
and their coefficients are constant. If \(U,V\) are the \(\ell\) low
columns, the entire augmented conormal is therefore

\[
H(t)=U(t)K V(t)^T,\qquad K\in\operatorname{Mat}_{\ell,\ell}(\mathbb C).
\tag{4}
\]

This parametrization is injective, so that conormal has dimension
exactly \(\ell^2\).

### 3. The actual remaining first-arm equations

Every entry of \(y_i^TU(t)\) and \(z_i^TV(t)\) vanishes at \(t_i\).
Write

\[
y_i^TU(t)=(t-t_i)\alpha_i(t),\qquad
z_i^TV(t)=(t-t_i)\beta_i(t),
\]

where both polynomial row vectors have degree at most \(s-1\). The
full first-arm equations are exactly

\[
\alpha_i(t)K\beta_i(t)^T\equiv0,
\qquad i=1,\ldots,r.\tag{5}
\]

Each polynomial in (5) has degree at most \(2s-2=a-3\), so these are
at most \(r(2s-1)=r(a-2)\) scalar linear constraints on the SAME
\(\ell^2\) entries of \(K\). Their dependence through the common
actual factors is fully retained. Rank-nullity proves (1) for generic
long factors. Matrix rank is maximal on a nonempty open; hence the
same upper bound on tangent rank holds for every specialization of
the long factors at these nodes.

The proof works for every distinct-node tuple. The ordered configurations
on the fixed rational normal curve form an irreducible parameter space,
and the finite distinct-node chart is dense. The corresponding excessive
rank minors thus vanish identically on that space, extending the bound
to repeated and infinite nodes as well. A change of basis in \(A\)
does not change the rank.

### 4. A simple uniform positive range

By (3), \(\ell\ge\lceil m/2\rceil\), while \(r\le am/2\). Hence

\[
\ell^2-r(a-2)
\ge\frac{m^2}{4}-\frac{a(a-2)m}{2}
=\frac{m(m-2a(a-2))}{4}.
\]

The hypothesis in (2) also implies \(m>s(a-2)\) and \(m\ge a\).
The bound is positive, proving (2). The exact integer lower bound (1)
can be stronger; (2) is only a convenient sufficient range. QED.

## Relationship to the conic computation and the remaining proof problem

For \(a=3\) and \(m=2h\), one has \(r=3h\), \(\ell=h\), and (1)
becomes \([h^2-3h]_+\). The companion
[conic interpolation proof](../fiber/CONIC_INTERPOLATION_OBSTRUCTION.md)
proves equality by showing that its two divided-evaluation planes range
independently over generic Grassmannians. No such equality or dominance
is asserted here for higher \(a\). Only the dimension upper bound on
the actual coefficient map is used, so the obstruction holds regardless
of its rank or further special dependencies.

This rules out a uniform full-Jacobian proof that forces the entire odd
first axis onto a rational normal curve for all widths. It does not rule
out deformations away from that curve, the largest-axis curve method,
the actual mixed map with unrestricted first factors, or a higher-order
fiber argument. A deficient Jacobian measures the tangent space of a
fiber; it does not by itself give the actual local fiber dimension.
General injectivity of the shared-factor residual map remains unproved.

Only this proof text is added. No numerical family scan, new certificate
dump, active Lean change, or official submission is part of this result.
