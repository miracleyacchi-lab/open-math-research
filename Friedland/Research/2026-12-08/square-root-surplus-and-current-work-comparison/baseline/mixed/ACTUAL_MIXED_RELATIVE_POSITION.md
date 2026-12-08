# Actual mixed-arm relative position and a precise failed transfer

2026-12-08 JST. This note addresses the original joint map with shared actual
long-factor pairs. Its statements hold in arbitrary finite dimensions. It
does not assert that the required generic joint rank has now been proved.

## 1. The actual map and its parameter dependencies

Work over \(\mathbb C\). Fix actual pairs \((y_i,z_i)\in B\times C\), a direct
sum \(A=\bigoplus_G A_G\), and each group's own full marked first factors.
Let \(d_G=\dim A_G\), \(b=\dim B\), \(c=\dim C\), and \(L=b+c-2\).

The local conormal \(W_G\) consists of the trilinear forms in
\(A_G^*\otimes B^*\otimes C^*\) annihilating:

1. every first-only arm \(A_G\otimes y_i\otimes z_i\);
2. both long arms at each of group \(G\)'s own full marked points.

These are the original tensor equations, including any dependencies among the
marked \(y_i\)'s or \(z_i\)'s. We work on an open set where
\(\delta_G=\dim W_G\) is constant. At a mixed mark \(j\), put

\[
H_j=(B/\langle y_j\rangle)^*\oplus(C/\langle z_j\rangle)^*.
\]

For an actual first-factor component \(x\in A_G\), define

\[
M_{j,G}(x):W_G\longrightarrow H_j,\qquad
F\longmapsto \bigl(F(x,-,z_j),F(x,y_j,-)\bigr).
\tag{1}
\]

The first-only equations make (1) well defined. Its dependence on \(x\) is
linear, while its matrix entries inherit the same shared \((y_i,z_i)\) and
the equations defining \(W_G\). They are not independent indeterminates.

For \(k\) mixed marks, the remaining problem is injectivity of

\[
\Phi_{\mathbf x}:\bigoplus_G W_G\longrightarrow\bigoplus_{j=1}^k H_j,
\qquad
(F_G)_G\longmapsto
\left(\sum_G M_{j,G}(x_j^G)F_G\right)_j.
\tag{2}
\]

The previous promotion argument proves generic individual injectivity in its
stated local ranges, simultaneously on a common actual-factor open. Neither
that fact nor \(\sum_G\delta_G\le kL\) proves injectivity of (2).

## 2. Exact exterior-coefficient criterion

This criterion retains all dependencies in (1). It does not require an image
family to dominate a Grassmannian.

For each \(G\), put \(H=\bigoplus_jH_j\), and write

\[
N_G(\mathbf x_G):W_G\longrightarrow H,\qquad
N_G(\mathbf x_G)F=(M_{j,G}(x_j^G)F)_j.
\]

Choose a basis \(w_{G,1},\ldots,w_{G,\delta_G}\) of \(W_G\), and form the
homogeneous vector-valued polynomial

\[
\omega_G(\mathbf x_G)=
N_G(\mathbf x_G)w_{G,1}\wedge\cdots\wedge
N_G(\mathbf x_G)w_{G,\delta_G}
\in \bigwedge^{\delta_G}H.
\tag{3}
\]

For \(\delta_G=0\), set \(\omega_G=1\). Let \(C_G\) be the linear span of the
coefficient vectors of (3).

**Proposition 1.** There exists a tuple of actual mixed first factors for
which (2) is injective if and only if the wedge product map

\[
\bigotimes_G C_G\longrightarrow
\bigwedge^{\sum_G\delta_G}H
\tag{4}
\]

is nonzero.

**Proof.** The top exterior power of (2) is
\(\bigwedge_G\omega_G(\mathbf x_G)\). The variables \(\mathbf x_G\) belonging
to different groups are disjoint. Therefore its coefficients are exactly
the wedge products of one coefficient vector from each \(\omega_G\),
without cancellation between different tuples of monomials. It is a
nonzero polynomial precisely when (4) is nonzero. A nonzero polynomial over
\(\mathbb C\) is nonzero somewhere and on a nonempty Zariski open. Its
nonvanishing is precisely injectivity of (2). \(\square\)

Changing a basis of \(W_G\) multiplies (3) by a nonzero scalar, so the test is
intrinsic. The coefficient span also equals the span of all values of
\(\omega_G\): a linear functional annihilates all values exactly when it
annihilates every polynomial coefficient.

For one mixed mark, the number of possible monomial coefficients is

\[
\dim C_G\le {d_G+\delta_G-1\choose \delta_G}.
\tag{5}
\]

For a pair group this is at most \(\delta_G+1\), regardless of the dimension
of the target Grassmannian. For a quadruple it is at most
\({\delta_G+3\choose3}\). The image may therefore be highly constrained while
still satisfying (4).

The criterion applies over the rational function field of the common actual
long-factor coordinates and own marked first factors, on any constant-rank
chart for the \(W_G\)'s. Thus it is also an exact generic criterion. It does
**not** assert nonvanishing of (4) for the Friedland residuals; that is a
remaining mathematical obligation.

## 3. A pair-group criterion using its actual matrix pencil

Suppose there is one mixed mark and one pair group. Fix actual mixed
components for all other groups. Assume their sum map is injective, with
image \(U\subset H\). Write \(D=\dim W_2>0\), choose a basis \(e_0,e_1\)
of \(A_2\), and let

\[
P_0=\pi_U M_2(e_0),\qquad
P_1=\pi_U M_2(e_1):
W_2\longrightarrow Q=H/U.
\]

The pair component \(x=e_0+\lambda e_1\) gives the actual pencil

\[
P(\lambda)=P_0+\lambda P_1.
\tag{6}
\]

**Proposition 2.** The following conditions are equivalent:

1. for some actual pair component \(x\), its image is disjoint from \(U\)
   and \(M_2(x)\) is injective;
2. \(P(\lambda)\) has column rank \(D\) over \(\mathbb C(\lambda)\);
3. the following coefficient map is injective:

\[
\begin{aligned}
T_D: W_2^{\oplus D}&\longrightarrow Q^{\oplus(D+1)},\\
(v_0,\ldots,v_{D-1})&\longmapsto
(P_0v_0,\ P_0v_1+P_1v_0,\ldots,
P_0v_{D-1}+P_1v_{D-2},\ P_1v_{D-1}).
\end{aligned}
\tag{7}
\]

**Proof.** A nonzero full minor of the homogeneous pencil is nonzero on a
nonempty open of \(\mathbf P^1\), and hence at a finite \(\lambda\).
This proves equivalence of 1 and 2.

The kernel of (7) is the space of polynomial vectors

\[
v(\lambda)=v_0+\lambda v_1+\cdots+\lambda^{D-1}v_{D-1}
\]

such that \(P(\lambda)v(\lambda)=0\). Thus 2 implies 3.

Conversely suppose the normal rank is \(\rho<D\). If \(\rho=0\), any
nonzero constant vector gives a kernel element. Otherwise choose \(\rho\)
independent columns and \(\rho\) rows giving a nonzero determinant
\(\Delta(\lambda)\). Add a further column. Cramer's rule gives a relation
whose coefficient on this further column is \(\Delta\), and whose other
coefficients are signed \(\rho\times\rho\) minors. The relation holds on the
selected rows and, by normal rank \(\rho\), on every row over
\(\mathbb C(\lambda)\). All coefficients are polynomials of degree at most
\(\rho\le D-1\), and \(\Delta\ne0\). Hence (7) has nonzero kernel. \(\square\)

This is an elementary polynomial-kernel formulation of a standard matrix
pencil test; no novelty claim is made for the linear algebra.

### Avoiding any arbitrary choice of quotient coordinates

Let \(R:V\hookrightarrow H\) be the actual injective sum map of the other
groups, so \(U=\operatorname{im}R\). Formula (7) is equivalently the full
column rank of the actual block map

\[
\begin{aligned}
\widetilde T_D:
W_2^{\oplus D}\oplus V^{\oplus(D+1)}
&\longrightarrow H^{\oplus(D+1)},\\
(\mathbf v,\mathbf u)&\longmapsto
\bigl(M_2(e_0)v_0-Ru_0,\\
&\quad M_2(e_0)v_1+M_2(e_1)v_0-Ru_1,\ldots,\\
&\quad M_2(e_1)v_{D-1}-Ru_D\bigr).
\end{aligned}
\tag{8}
\]

Indeed projection modulo \(U\) maps its kernel to \(\ker T_D\), and every
element of \(\ker T_D\) has unique lifts \(u_i\), since \(R\) is injective.
This gives an isomorphism of kernels. The same entries of the original
matrices recur in the blocks of (8); those repeats are essential.

For generic own factors and common pairs, the other mixed components may
also be treated as independent rational parameters. Consequently (7) or (8)
is an exact criterion for the existence of a generic joint witness, not a
criterion restricted to independently moving target planes.

### The existing \(4+3+2\) stress family

For the already recorded family \(a=9\), even \(m\ge70\), the floor
allocation has one mixed mark and

\[
\delta_4=46,\qquad \delta_3=0,\qquad D=\delta_2=m+22,\qquad L=2m-2.
\]

Fix an actual quadruple component with injective image \(U\). Then

\[
\dim Q=L-46=2m-48,\qquad
\dim Q-D=m-70\ge0.
\]

Although neither image family dominates its full Grassmannian with common
long factors fixed, the desired relative rank is precisely full column rank
of (7) for these **actual** matrices. The upper bound on a polynomial
failure certificate is \(D-1=m+21\).

This identifies a definite missing theorem: prove the actual generic
injectivity of (7), or equivalently prove (4) is nonzero. No such uniform
nonvanishing is proved here. The \(a=9\) original family already has prior
all-width results; this reformulation does not create new case coverage.

### Why a bounded-degree search needs an additional geometric theorem

The degree \(D-1\) in Proposition 2 cannot be replaced by an absolute
constant from pencil size and individual injectivity alone. For arbitrary
\(D\), put \(H=\mathbb C^{D+1}\) with basis
\(u,e_0,\ldots,e_{D-1}\), \(U=\langle u\rangle\), and define

\[
M(\lambda)v=v_{D-1}u+
\sum_{j=0}^{D-2}(v_j-\lambda v_{j+1})e_j.
\]

This is injective at every finite \(\lambda\): the \(u\) coordinate first
gives \(v_{D-1}=0\), and the recurrence gives every other coordinate zero.
The inclusion \(U\hookrightarrow H\) is also injective, and the combined
domain has dimension \(D+1=\dim H\). Nevertheless, their images meet in
\(U\), because

\[
M(\lambda)(\lambda^{D-1},\lambda^{D-2},\ldots,1)=u.
\]

Modulo \(U\), every polynomial kernel vector is a polynomial multiple of
the displayed vector. Its smallest possible degree is therefore \(D-1\).
Tests truncated at degree \(D-2\) would incorrectly certify absence of a
polynomial kernel. The example is an abstract matrix pencil, not a claim
that these spaces are realized by the full Friedland marked constraints.
It proves that a uniform shorter truncation must use additional properties
of those actual constraints. The negative controls in the verifier test
exactly this recurrence and its shortest degree.

## 4. Why a tempting bilinear-transfer argument cannot work

The previous bilinear-nonannihilation-gale proof uses a strong condition:
for every nonzero source residual \(F\) and nonzero receiver covector
\(\lambda\), some independently variable scalar coefficient has a nonzero
bilinear pairing. A maximum-rank derivative argument then excludes a
nonzero right kernel and left kernel simultaneously.

For the actual mixed map of one group, the analogous bilinear map is

\[
\beta_G:W_G\times H_j^*\longrightarrow A_G^*,\qquad
\beta_G(F,\lambda)(v)=\lambda(M_{j,G}(v)F).
\tag{9}
\]

**Proposition 3.** If \(W_G\ne0\) and \(L>d_G\), it is impossible to have

\[
\beta_G(F,\lambda)\ne0
\quad\text{for every }F\ne0,\lambda\ne0.
\tag{10}
\]

**Proof.** Fix any nonzero \(F\). The span of all \(M_{j,G}(v)F\), as
\(v\) ranges over \(A_G\), has dimension at most \(d_G\), because the map is
linear in \(v\). Since \(L>d_G\), that span has a nonzero annihilator
\(\lambda\in H_j^*\). For this pair, \(\beta_G(F,\lambda)=0\). \(\square\)

This obstruction holds for every actual pair tuple and every local
conormal; no genericity assumption is involved. In particular the naive
transfer fails for pair, triple and quadruple groups when \(2m-2>d_G\).

More generally, if a bilinear map
\(R\times\Lambda\to\mathbb C^d\), with
\(\dim R=u>0\), \(\dim\Lambda=v>0\), has no nonzero zero pair, then

\[
d\ge u+v-1.
\tag{11}
\]

Indeed the \(d\) scalar bilinear equations define hyperplane sections of the
Segre variety \(\mathbf P(R)\times\mathbf P(\Lambda)\), whose dimension is
\(u+v-2\). A linear subspace of codimension at most this dimension meets the
Segre variety over \(\mathbb C\), by the projective dimension theorem.
Thus an empty zero locus requires at least \(u+v-1\) equations.

One can apply the first, elementary argument even to the combined
first-factor variations of every group at a fixed mixed mark: for any fixed
global residual tuple their span in \(H_j\) has dimension at most
\(\sum_Gd_G=a\). In the sorted square range \(m\ge a\ge3\),

\[
L=2m-2>a.
\]

Thus universal nonannihilation on the entire ambient left space cannot be
obtained by those variations alone.

### What this obstruction does and does not say

At a maximum-rank parameter, derivatives are paired only with the
**actual right and left kernels**, which may be much smaller and correlated
with the current matrices. Proposition 3 does not produce a left-kernel
vector for the joint map. Its annihilating covector may be unrelated to the
joint cokernel. Therefore it does not prove rank defect, even at a single
actual configuration.

The prior Gale proof remains valid: it uses specially reduced source and
receiver spaces and many genuinely independent coefficients. It never
asserts (10) for the present entire \(W_G\) and \(H_j^*\). A valid mixed-arm
proof may use a kernel-restricted incidence argument, variations of common
long factors, higher-order perturbations, or the exact criteria above.

## 5. Verification and remaining scope

The script verify_mixed_audit.py reconstructs local conormals directly from
literal rank-one equations for the dependent-column configuration

\[
(a,b,c;r)=(9,14,14;51),\qquad
(t_4,t_3,t_2)=(22,17,11),
\]

with one common mixed mark. Both the quadruple and triple own marked long
columns are dependent. It checks local dimensions \((8,0,4)\), checks the
actual joint map, and checks the block map (8) using the same matrices. The
fixture checks the formulation and coefficient ordering; it is not an
extrapolation to arbitrary \(m\), and it adds no new original case.

The independent chart audit and two-prime targeted chart replays are in
CHART_AUDIT.md. The prior rank-one-generated jet/Rado criterion was also
read; its hypothesis does not say these arbitrary mixed pencil coefficient
matrices are rank-one generated. No such hypothesis is asserted here.

The proved statements here are the exact relative criteria, the bounded
polynomial failure certificate, and the impossibility of the strong
whole-space bilinear transfer. **General actual mixed-arm injectivity
remains open.** These statements are rigorous reformulations or proof-method
barriers, not new Friedland coverage or a counterexample.

## Pinned dependencies

- projective-pencil-image/PROOF.md, blob
  d8ea3d9e3520728d19a7d918fc0fb453c2615ded, audited separately.
- bilinear-nonannihilation-gale/PROOF.md, blob
  da3263ebac48254b12412a25f8be4970da6c0982, source and exact scope of the
  strong condition compared in Section 4.
- dual-jet-matroid/PROOF.md, blob
  ffc4e4bcfa0924d3482922cb85c7faf28b33f180, prior rank-one jet criterion.
- uniform-satellite-overmark/MIXED_NEXT.md, blob
  f5c4918d870163de000d5b57ccc5bfca8cc4dec8, actual mixed map and promotion.
- quadruple-satellite-merging/PROOF.md, blob
  25a939eca6d6d8f61020276bed7ea2bb128b4ba1, exact local quadruple rank and
  the \(4+3+2\) allocation.
- The preceding fixed-common-pair dominance obstruction is retained,
  without modification, as a source copy with its parent publication and
  local hash in the provenance manifest.
