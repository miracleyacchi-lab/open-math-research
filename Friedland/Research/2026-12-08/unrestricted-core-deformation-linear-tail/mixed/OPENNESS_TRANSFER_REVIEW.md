# Independent review: transferring all-subspace detectors off a star core

2026-12-08 JST. Requested by the parent continuation while the mixed-arm
audit was being completed. The transfer theorem below is valid. Its
application requires the stated detector hypothesis on the **entire**
special core conormal and a genuinely fixed-size homogeneous strip map.
It does not create a detector of a larger rank than the hypothesis supplies.

## 1. A precise transfer theorem

Let \(M\) be an irreducible complex algebraic variety of actual mixed core
tuples. Let \(E\) be a fixed ambient core-dual space and let

\[
C_\mu:E\longrightarrow F,\qquad K_\mu=\ker C_\mu
\]

be a matrix with regular entries in \(\mu\). No constancy of
\(\dim K_\mu\) is assumed.

For each fixed actual head parameter \(p\), suppose that its admissibility
and its chosen radial pivot hold on an open subset \(O_p\subset M\).
On that subset let

\[
A_{\mu,p}:T\longrightarrow R,\qquad
B_{\mu,p}:E\longrightarrow R
\]

be regular matrices, where \(\dim T=n\) is fixed. Thus
\(\operatorname{rank}A_{\mu,p}\le n\) for dimensional reasons. Rational
expressions obtained by radial elimination are allowed after restricting
to their nonzero-pivot open.

Fix a positive integer \(d\). Suppose there is \(\mu_0\in M\) such that
for **every** \(d\)-plane \(V\subset K_{\mu_0}\), an admissible actual head
\(p\) satisfies

\[
\operatorname{rank}A_{\mu_0,p}=n,\qquad
\operatorname{rank}
\bigl[A_{\mu_0,p},\,B_{\mu_0,p}|_V\bigr]=n+d.
\tag{1}
\]

Then there is a nonempty open \(\Omega\subset M\) containing \(\mu_0\)
such that the same assertion holds for every \(\mu\in\Omega\) and every
\(d\)-plane \(V\subset K_\mu\). Moreover a **finite fixed list of actual
heads** suffices on \(\Omega\).

Here the second rank is equivalent to injectivity on \(V\) after quotienting
by \(\operatorname{im}A_{\mu,p}\), because the homogeneous strip has exactly
\(n\) columns and full column rank.

### Proof

The incidence variety

\[
\mathcal G_d
=\{(\mu,V)\in M\times\operatorname{Gr}(d,E):
C_\mu|_V=0\}
\tag{2}
\]

is closed: the restriction of \(C_\mu\) to the tautological bundle vanishes.
Its projection \(\pi:\mathcal G_d\to M\) is proper, since the Grassmannian
is projective. This remains true at every kernel-dimension jump.

For a fixed \(p\), the admissibility, pivot and two maximal-rank conditions
define an open subset \(U_p\subset\mathcal G_d\). These assertions can be
checked in any Grassmannian frame chart; changing the frame multiplies
relevant minors by invertible transition matrices.

By (1), the \(U_p\)'s cover the projective fiber
\(\mathcal G_{d,\mu_0}=\operatorname{Gr}(d,K_{\mu_0})\). Its
quasi-compactness gives a finite subcover
\(U_{p_1},\ldots,U_{p_N}\). Put

\[
Z=\mathcal G_d\setminus\bigcup_{\ell=1}^N U_{p_\ell}.
\]

Then \(Z\) is closed, so \(\pi(Z)\) is closed by properness. The fiber over
\(\mu_0\) is empty, so

\[
\Omega=M\setminus\pi(Z)
\]

is a nonempty open containing \(\mu_0\). For every \(\mu\in\Omega\), every
\(d\)-plane in \(K_\mu\) belongs to one of the selected good sets. This is
the asserted property, using the same finite list of actual heads.
\(\square\)

## 2. Kernel shrinkage and the final small remainder

A drop in \(\dim K_\mu\) does **not** invalidate the proof. All incidences
are embedded in the fixed ambient Grassmannian; no locally free kernel
bundle and no flatness of the family \(K_\mu\) are needed.

If \(\dim K_\mu\ge d\), every subspace
\(S\subset K_\mu\) of dimension at most \(d\) extends to a \(d\)-plane in
\(K_\mu\). A head injective on that plane is injective on \(S\).
Thus the transfer supplies the usual removal of
\(\min(d,\dim S)\) dimensions from every residual subspace in that core.

If parameter values with \(\dim K_\mu<d\) are also needed, one can run the
argument for each \(\operatorname{Gr}(j,E)\), \(1\le j\le d\), and intersect
the resulting finitely many opens. Whenever
\(\dim K_{\mu_0}\ge d\), the original \(d\)-plane hypothesis already implies
all these smaller hypotheses by extension. This avoids a vacuous
\(d\)-Grassmannian fiber being mistaken for a small-remainder detector.

## 3. Expected rank of the unrestricted core

Let the core have format \(A\otimes B_0\otimes C_0\), with dimensions
\(a,h,h\), and \(k\) full marked points. Suppose

\[
1\le k\le a,\qquad k\le(h-1)^2+1.
\tag{3}
\]

There is a nonempty open of unrestricted mixed tuples on which

\[
\dim K_\mu=ah^2-k(a+2h-2).
\tag{4}
\]

Here is a direct calculation, allowing the long marked factors themselves
to be dependent. On the open where the \(k\) first factors are independent,
change first-factor coordinates to make them \(e_1,\ldots,e_k\).
The \(k\) actual products \(y_i\otimes z_i\) are generically independent.
For each unused first coordinate, the corresponding bilinear form therefore
has \(h^2-k\) dimensions after the first-arm equations.

For a used first coordinate \(i\), the two own long-arm conditions first
confine its bilinear form to

\[
(B_0/\langle y_i\rangle)^*
\otimes(C_0/\langle z_i\rangle)^*,
\]

of dimension \((h-1)^2\). The remaining \(k-1\) pair evaluations are
generically independent there, since \(k-1\le(h-1)^2\): projected actual
rank-one pairs can be specialized to distinct coordinate products.
For every marked \(i\), this independence is a nonempty polynomial open;
their finite intersection is nonempty in the common irreducible pair
parameter space. Thus each used coordinate contributes
\((h-1)^2-(k-1)\) dimensions.

Adding all first-coordinate contributions gives

\[
\begin{aligned}
\dim K_\mu
&=(a-k)(h^2-k)+k\bigl((h-1)^2-k+1\bigr)\\
&=ah^2-k(a+2h-2).
\end{aligned}
\]

This is the expected corank and yields a nonempty rank open. Since \(M\)
is irreducible, that open intersects the nonempty detector open from
Section 1.

For comparison, if all long factors coincide with one star pair and the
\(k\) first factors are independent, the core tangent dimension is only

\[
a+2k(h-1).
\]

The unrestricted tangent dimension exceeds it by exactly \(a(k-1)\).
The transfer theorem can remove this **core dimension loss** while
retaining the same detector capacity \(d\). It does not increase \(d\).

## 4. Exact points requiring verification in an application

The following are hypotheses of the theorem, rather than optional
technicalities.

- **Full special-core coverage.** The premise concerns every \(d\)-plane
  in the entire \(K_{\mu_0}\). A detector constructed only for coordinate
  lower ideals must first be extended to that statement by the proved
  invariant bad-locus/Borel argument. A theorem only about the product of
  reserved factors is not by itself the premise.

- **Stable head admissibility.** For each of the finitely many selected
  actual heads, its data must still define an allowed actual tensor
  configuration near \(\mu_0\). Open requirements such as distinct nodes
  and nonzero radial pivots meet this condition. A hidden closed
  compatibility equation with \(\mu\), imposed only at the star, would
  require a separate extension argument. Describing heads as independent
  actual factor coordinates avoids this issue.

- **Full column rank of the homogeneous strip.** It matters that the
  homogeneous block has \(n\) columns. If one merely knows rank \(n\)
  at the special point but it can increase elsewhere, the condition
  “augmented rank at least \(n+d\)” is insufficient. For example
  \(A_\mu=[e_1,\mu e_2]\), \(B=e_2\) has homogeneous rank \(1\) and
  augmented rank \(2\) at \(0\); off \(0\), both ranks are \(2\), so the
  quotient contribution disappears. This example does not apply when
  \(n=a\nu\) is the actual fixed number of homogeneous strip unknowns.

- **No upgrade from \(\rho\) to \(\gamma\).** The prior
  ALL_ODD_BOUNDARY_DETECTORS theorem has guaranteed rank
  \(\rho=s-1\), while its available residual row count is
  \(\gamma=\rho+(s\bmod4)\). At the nonzero remainders it explicitly
  does not prove rank \(\gamma\). The transfer is valid with \(d=\rho\)
  from that theorem, provided full special-core coverage is established.
  An application with \(d=\gamma>\rho\) requires a separate full-rank
  detector theorem.

Subject to these precise identifications, no quotient or dimension-jump
obstruction invalidates the proposed openness transfer. This review does
not independently reprove a new special-core detector theorem or claim
new original coverage; it verifies the transfer step and unrestricted
core rank calculation.
