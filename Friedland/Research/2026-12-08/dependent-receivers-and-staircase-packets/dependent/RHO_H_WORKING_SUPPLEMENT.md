# Supplementary actual residual-block calculations

2026-12-08. Working supplement by `/root/uniform_proof`.
This file preserves two symbolic calculations from the dependent-column
investigation. It is not an additional publication or acceptance gate.
The accepted general dimension statement is to be read from the separately
frozen `GENERAL_MULTIPLE_THREE.md`; the observations below have not received
the independent final-hash review requested for that file. No new numerical
search or extrapolation is used here. The original square conjecture remains
open, and no unrestricted assembly of these residual blocks is asserted.

The source for the actual relation-space notation and the three-normal
calculation is `PROOF.md`, SHA256
`1cc899ed7bbe1113495752bbd4b002c856eec0aa8eed1ee3d060b4799e128806`,
Sections 1–3. The source remains unchanged.

## 1. A positive residual in one three-label relation packet

Let `dim A=3`, let `t=b+s`, and assume `b≥2s+3`. Write

\[
L=P^\perp,\qquad N_i=(P+A\otimes y_i+x_i\otimes B)^\perp,
\qquad \rho=b-2s-3.
\]

For a designated triple of labels, choose its third factors to be
`(1,0),(0,1),(1,1)`. The corresponding relation packet is the actual
kernel of `N_1⊕N_2⊕N_3→L` with the relation signs `(1,1,−1)`.
The normal-span theorem in the source gives its generic dimension `ρ`.
In particular, `N_1+N_2+N_3=L` does **not** kill this packet when `ρ>0`.

Here is the further evaluation calculation at the explicit actual-pair
witness used in that theorem. The first three marked B columns are
coordinate anchors. There are `s` paired B blocks, each receiving its two
coordinate products and one extra pair product, and there remain `ρ`
unpaired B columns. The anchor columns and the paired blocks vanish in
this two-dimensional third-factor packet. In an unpaired B column, let
the actual marked first vector be `x=(x_1,x_2,x_3)`, with all coordinates
nonzero. Its remaining scalar `d` has A-by-C matrix

\[
M(x,d)=
\begin{pmatrix}
0&d/x_1\\
-d/x_2&0\\
d/x_3&-d/x_3
\end{pmatrix}.
\tag{1}
\]

This follows by writing the three own B-arm equations as
`M=[[0,a],[b,0],[c,−c]]` and imposing `x^T M=0`.
For a fixed third vector `z=(z_0,z_1)`, the actual first-only probe
evaluates that scalar to

\[
d\left(\frac{z_1}{x_1},-\frac{z_0}{x_2},
\frac{z_0-z_1}{x_3}\right)\in A^*.
\tag{2}
\]

Take `z=(1,2)`. By choosing `x`, the three nonzero coordinates in
(2) can be any prescribed nonzero vector. Choose a list of such vectors
so that every subset of at most three is independent, for instance
`(1,λ,λ²)` at distinct nonzero `λ`. Divide the `ρ` unpaired B columns
into groups of three, with one possible final smaller group. For each
group, a probe whose B vector is the sum of its coordinate vectors and
whose C vector is `(1,2)` has rank equal to the number of columns in
that group. The groups have disjoint scalar variables. Thus the actual
evaluation rank at this witness is `min(3E,ρ)` after any whole-group
prefix of `E` probes, including the final shorter group.

Combined with the dimension-count lower bound, this gives the isolated
packet dimension `[ρ−3E]_+` on a nonempty actual-factor open for every
fixed `E`. It is a statement about this packet, with its private probes.
An optimal global count when many packets have nonzero remainders
modulo three still needs a compatible way to pool their actual probes;
the formula alone does not supply it.

For completeness, each paired B block is killed by the two-coordinate
calculation used in the general theorem: its actual first vectors are
`(1,2,3)`, `(2,3,1)`, and `(1,1,1)` at second vectors `f`, `g`, and
`f+g`. After the first two pair equations its residual two scalars have
coefficient matrix

\[
\begin{pmatrix}-1/6&2/3\\2/3&-1/2\end{pmatrix},
\qquad\det=-13/36.
\]

This ensures that the `ρ` variables retained in (1) are the complete
residual of this witness, not a selected subspace of a larger kernel.

## 2. A three-column residual with H B coordinates

This separate calculation concerns a restricted actual system with
`dim A=dim C=3` and `dim B=H`. At every B coordinate, impose the three
B-arm equations from pairs `(e_i,c_i)`, so the corresponding 3-by-3
matrix `M_j` has zero diagonal. In addition, impose one C-arm pair
`(x_j,b_j)` at each B coordinate, with all coordinates of `x_j` nonzero.
These equations are `x_j^T M_j=0`. Write

\[
S=\begin{pmatrix}0&1&-1\\-1&0&1\\1&-1&0\end{pmatrix},
\qquad D_j=\operatorname{diag}(x_j).
\]

The complete remaining matrix space at that coordinate is

\[
M_j=D_j^{-1}S\operatorname{diag}(h_{j0},h_{j1},h_{j2}).
\tag{3}
\]

Indeed, each column has its diagonal coordinate zero and satisfies one
independent equation, leaving one scalar. Thus the total residual
dimension is `3H`.

For `H=1`, one actual first-only probe has rank at most two because
every `M_0z` belongs to the same plane `x_0^⊥`. Three residual variables
therefore cannot be removed by one such probe. This is the local
one-column obstruction; replacing it by a dimension count would be
incorrect.

For `H=2` and `H=3`, the following two symbolic constructions remove all
`3H` variables with exactly `H` actual probes. They use the B factors of
the probes to take a finite Fourier transform; no independent scalar
functionals are inserted.

### H=2

Index B coordinates by `j=0,1`, choose

\[
x_j=(1,(-1)^j,1),
\qquad y_e=\sum_{j=0}^1(-1)^{ej}b_j\quad(e=0,1),
\]

and take third probe vectors `z_0=(1,1,1)` and `z_1=(1,1,2)`.
Let `H_{r,c}=Σ_j(-1)^{rj}h_{jc}`. In row `a`, the probe `e`
uses Fourier mode `r=e-d_a` modulo two, where `d=(0,1,0)`.
For each fixed `r`, selecting row `a` from probe `e=r+d_a` gives
the three equations with coefficient matrix

\[
\big(S_{ac}(z_{r+d_a})_c\big)_{a,c=0}^2.
\tag{4}
\]

The determinants for `r=0,1` are respectively `1,−1`.
The Fourier change of variables is invertible, so the two actual
probes kill all six variables.

### H=3

Let `ω` be a primitive cube root of unity. Index B coordinates by
`j=0,1,2`, and choose

\[
x_j=(1,\omega^j,\omega^{2j}),
\qquad y_e=\sum_{j=0}^2\omega^{ej}b_j\quad(e=0,1,2).
\]

Take `z_e=(1,λ_e,λ_e²)` with `(λ_0,λ_1,λ_2)=(1,2,3)`.
With `H_{r,c}=Σ_j ω^{rj}h_{jc}`, row `a` of probe `e`
uses mode `r=e-a` modulo three. Selecting `e=r+a` therefore
produces the independent mode matrix

\[
\big(S_{ac}(z_{r+a})_c\big)_{a,c=0}^2.
\tag{5}
\]

Its determinant is

\[
\lambda_r\lambda_{r+1}^{\,2}-
\lambda_r^{\,2}\lambda_{r+2},
\]

with indices modulo three. The three values are `1,14,−15`.
Thus three actual probes kill all nine variables.

Every integer `H≥2` is a sum of twos and threes. Splitting B accordingly
and using probes supported on one summand gives a full witness with
exactly `H` probes for this restricted system. It also gives the exact
rank `3E` of every prefix up to `H`. The factors are actual throughout.
For this supplementary observation, no claim is made that the restricted
system captures all residual variables in a proposed larger receiver;
that identification must be supplied in each application.

## 3. Scope of the saved calculations

The frozen general multiple-of-three theorem uses smaller C2/C3 packet
bases and a dimension-perfect assembly, so it does not rely on this
supplement. These calculations retain possible future tools for positive
three-label relation residuals and for pooling residual B columns. They
do not remove the remaining global congruence/allocation issue, do not
establish an all-`t` interpolation theorem, and are not claimed as a new
literature result.
