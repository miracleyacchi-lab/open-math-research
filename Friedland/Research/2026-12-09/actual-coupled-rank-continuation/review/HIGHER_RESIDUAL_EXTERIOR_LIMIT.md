# Higher residual: an exterior-span bound and the remaining criterion

Date: 2026-12-09. Scope: a limitation of a proposed sufficient method.
This note proves no defect of the original tensor variety and gives no
counterexample to Friedland's conjecture. The residual-one result in
[gradient/PROOF.md](../gradient/PROOF.md) remains unchanged.

## 1. Actual local system and its polynomial degree

Fix the actual common long-factor pairs. Let a plane have dimension two,
let the long dimensions be a,b, and assume 3 <= t < a <= b own points.
Write s=a+b-2t and L=a+b-2. Suppose the generic local conormal has
dimension d>0 and there are E external first-arm pairs, so

\[
2ab-t(a+b)-2E=d.
\]

Let V be the scalar bilinear-form space vanishing on the own t-by-t
square and at all external pairs. On the generic scalar-evaluation
rank locus,

\[
N=\dim V=(ts+d)/2,\qquad H=P^*\otimes V,\qquad\dim H=ts+d.
\]

For pairwise distinct own first directions x_j, the remaining own
conditions form the actual matrix

\[
B(\mathbf x):H\longrightarrow\bigoplus_{j=1}^t\mathbb C^s,
\qquad K(\mathbf x)=\ker B(\mathbf x).
\]

Its j-th block has s rows, each linear in the two coordinates of x_j.
On the generic local rank locus B has rank ts. No independent generic
subspaces replace these blocks.

Choose k>=1 of the E external labels as mixed receivers; keep their
actual long pairs fixed. Thus k<=E. Their receiver spaces W_j have
dimension L, since the external value vanishes, and W=direct sum W_j
has dimension kL. Their first components z_1,...,z_k in P vary
independently. The actual map
Phi_z:H -> W is linear in these 2k scalar coordinates. Define

\[
\mathscr P=\operatorname{span}\left\{
(\bigwedge^d\Phi_{\mathbf z})(\bigwedge^dK(\mathbf x))
\right\}\subseteq\bigwedge^dW.
\]

Zero images may be included. Each nonzero image is the Pluecker line
of an actual d-dimensional image, with all long pairs still fixed.

**Proposition.** On these generic rank loci,

\[
\boxed{\dim\mathscr P\le
\binom{2k+d-1}{d}(s+1)^{t-3}.}
\tag{1}
\]

**Proof.** A projective change of basis in P fixes three distinct own
directions. The induced change of all mixed components is absorbed by
the freely varying z_j, so this normalization preserves the attainable
span. Each of the remaining t-3 own directions contributes s linear
rows to B. Signed maximal minors of B give a polynomial generator of
the kernel exterior line, homogeneous of degree s in the two
coordinates of each remaining own direction. This polynomial has at
most (s+1)^(t-3) coefficient vectors. Common factors or denominators
from a kernel chart cannot enlarge their span.

Applying wedge^d Phi_z gives a polynomial homogeneous of total degree d
in 2k mixed coordinates. There are binom(2k+d-1,d) such monomials.
Every attained Pluecker vector lies in the span of the resulting
coefficient vectors, proving (1). Generic distinct directions suffice;
limits cannot enlarge this fixed linear span. QED.

For one moving own direction, the more immediate bound is s+1 for
the kernel Pluecker span of an s-by-(s+d) pencil. For d>1 this is
strictly smaller than dim wedge^d C^(s+d). Thus the one-direction
carrier-spanning step of the residual-one proof cannot be extended by
simply replacing vectors with full exterior powers.

## 2. Two strict obstructions to full receiver exterior span

Here s>=2 because t<a<=b, and k>=1.

**Case t=4,d=2.** We have L=s+6, and

\[
\binom{k(s+6)}2-(s+1)\binom{2k+1}2
=\frac k2\left[k(s^2+8s+32)-3s-8\right]>0.
\]

Indeed the bracket is at least s^2+5s+24. Therefore (1) implies
mathscr P is a proper subspace of wedge^2 W for every k.

**Case t=5,d=3.** We have L=s+8. For fixed L, the ratio

\[
\frac{\binom{kL}3}{\binom{2k+2}3}
=\frac L2\frac{kL-1}{2k+1}\frac{kL-2}{2k+2}
\]

increases with k>=1, since each of its last two positive factors does.
At k=1,

\[
\binom{s+8}3-4(s+1)^2
=\frac{s^3-3s^2+98s+312}{6}>0.
\]

For s>=2 the numerator equals (s-1)^3+95s+313. Consequently

\[
\binom{k(s+8)}3>
(s+1)^2\binom{2k+2}3
\]

for all k>=1, and mathscr P is a proper subspace of wedge^3 W.
These inequalities use only actual parameter degrees; no numerical
sampling or assumption about generic independent receiver spaces is
involved.

## 3. The weaker criterion that actually completes the block system

For p plane blocks with the same local residual d, define mathscr P_i
from each block's actual conormal and mixed map, using one fixed common
long-factor tuple. The necessary and sufficient remaining condition is

\[
\boxed{\exists\omega_i\in\mathscr P_i:\quad
\omega_1\wedge\cdots\wedge\omega_p\ne0
\quad\text{in }\bigwedge^{pd}W.}
\tag{2}
\]

To see sufficiency, express each omega_i as a finite linear combination
of actual attained Pluecker vectors. Multilinearity of the exterior
product makes at least one selection of one actual vector from each
block nonzero. Own first directions and mixed components in distinct
blocks are independent parameters, so these choices coexist while
preserving the same long factors. Their image d-planes form a direct
sum. Necessity follows by taking the exterior vectors of such a direct
sum. Genericity then follows from a nonzero minor on the common
parameter space.

For an even split c=2p, r=pt+k, the critical dimension budget is

\[
r(a+b+c-2)-abc=kL-pd\ge0.
\]

This budget allows (2) but does not prove it. Proving full exterior span
for every block would suffice; Section 2 shows that this stronger target
is unavailable in two basic cases. A suitable chain extension must
instead certify a nonzero product (2), or exhibit enough explicit
exterior coefficient vectors to make that product nonzero.

A proper Pluecker span does not prevent (2): the p coordinate d-planes
in C^(pd) have one-dimensional exterior spans whose product is a nonzero
volume form. Thus the bounds above identify the next proof obligation;
they do not settle the higher-residual completion problem.
