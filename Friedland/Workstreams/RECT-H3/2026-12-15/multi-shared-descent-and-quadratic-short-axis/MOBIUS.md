# Seed-free short-third tails from Möbius shared radial transport

**M.** Let \(a\ge4,\ a\le b<c<a+b-2\), and let \(r_0\)
be any positive integer budget at \((a,b,c)\) such that
\[
 J=4r_0-a(b+c-a+2)>0.
\]
Put \(r=r_0+1\) as a notation only, not necessarily a
critical rank. Let \(\mathcal C_{\rm old}\) be the generic
literal old conormal for \(r_0\) labels, of dimension \(\nu\),
and, for generic \(y_0,z_0\), define
\[
 h_{\rm rad}=\operatorname{rank}\big(T\mapsto T(-,y_0,z_0):
      \mathcal C_{\rm old}\to A^*\big).
\]
With \(r_0+a\) labels at \((a,b+2,c+2)\), the new actual
generic conormal has dimension at most
\[
   \nu-\min(h_{\rm rad},J)
   \le \max(0,\nu-\min(2,J)).
\]
The second inequality uses \(h_{\rm rad}\ge\min(\nu,2)\).
The formula also covers \(\nu=0\) with \(h_{\rm rad}=0\).
There is no budget side gate beyond \(J>0\); no old
independence or old full-span seed is assumed. The final
section gives a uniform explicit cubic width past which this
proves original critical H3 for every fixed a and gap, and
specifies what remains outside the region.

## Exact shared base with one inactive antisymmetric variable

Use the shared-owner construction from the companion note,
now deliberately taking \(v_i=u_i\) for all \(a\) new-coordinate
factors. Write \(t=a-1\). The fixed pure new labels and the
single genuine shared mark are
\[
 (e_i,y'_i,z'_i)\ (i\le t),\qquad
 (e_a,y_0+y'_a,z_0+z'_a),\qquad y'_i=z'_i=(1,u_i),
\]
with the \(u_i\) distinct. In each active row, the pure new
matrix tangent plus another pure ordinary arm still fills all
four new-new entries. In the inactive row, the pure ordinary
products span exactly the three symmetric entries. Therefore
retain one scalar new-new conormal there,
\[
 H_a(Y,Z)=w(Y_1Z_2-Y_2Z_1).
\]
In the cross sectors \(F,G\) use the same functions \(f_j,g_j\)
and linear forms \(m_j=\ell_j=(-u_j,1)\) as the companion
proof. In particular the inactive cross functions still
contain the exact terms \(-T_{0,a}(y,z_0)Z_1\) and
\(-T_{0,a}(y_0,z)Y_1\), because the old arms of the shared
mark are unchanged. Its two new-axis arms now yield
\[
 T_{0,a}(y_0,z_0)=0,\qquad
 f_a(y_0)=-w,\quad g_a(z_0)=w,
\]
and its active A-arms yield
\[
 T_{0,j}(y_0,z_0)+(u_a-u_j)(f_j(y_0)+g_j(z_0))=0
 \quad (j<a).
\]
The old pair conditions are unchanged, with both diagonals
now \(D_u\). All formulas are direct evaluations of actual arms.

## First derivative and one second scale

Use pure new tilts \(dY_i,dZ_i\) towards old axes. The
literal new-only relations used at each active row are
unchanged except that the annihilator weights are now
\((u_i-u_j)^2\). The test for their derivatives is, for
each \(j<a\),
\[
 \frac{f_j(dY_i-dY_j)+g_j(dZ_i-dZ_j)}{u_i-u_j}
      =\theta_j\quad(i\ne j).
\]
At inactive row \(a\), the \(t-3\) ordinary relations have
coefficients \(\alpha\) annihilating \(1,u,u^2\) on indices
\(i\le t\). Their differentiated test is
\[
 \sum_i\alpha_i\{(u_i-u_a)(f_a(dY_i)+g_a(dZ_i))
       -T_{0,a}(dY_i,z_0)-T_{0,a}(y_0,dZ_i)\}=0.
\]
There is no derivative of \(H_a\), since these tilts point
towards old factors. Thus local test dimension is
\(\mathcal A+1=a(a-3)-1\), one more than in the original
rank-four new-new construction.

Put \(dY_i=Y_i+\lambda p_i y_0\),
\(dZ_i=Z_i+\lambda p_i z_0\) for free \(Y_i,Z_i\), choosing
\(p_i=u_i^2\). For active row \(j\), the leading
coefficient is \((u_i+u_j)(f_j(y_0)+g_j(z_0))\) modulo
constant sequences, which is a nonzero fixed mode times the
specified scalar. The leading inactive test is zero, by
the shared equations. The exact leading map \(L\) therefore
has kernel inside the condition \(T_0(-,y_0,z_0)=0\).
Its rank \(\ell\) is at most \(h_{\rm rad}-1\) when
\(h_{\rm rad}>0\): all possible old radial outputs already
have their coordinate \(a\) zero, which cuts the generic
image by one (choose the basis generically, or use GL(A)
equivariance). If \(h_{\rm rad}=0\), then \(\nu=0\)
by nonzero trilinear evaluation, and then \(L=0\).
Apply first-order tests from \(Y_i,Z_i\) on \(\ker L\),
modulo \(\operatorname{im}L\). This is an actual
two-stage linear pencil, using a leading minor in
\(\lambda\) to keep the rank of \(L\) plus the projected
test. After fixing a finite such \(\lambda\), a leading
minor in the actual tangent perturbation parameter lifts
the derivative rank at the shared base.

## Rank estimates after projection

We bound the kernel of restriction to \(T_0\) and the image separately. To bound the kernel take \(T_0=0\). In the shared
constraints \(P=F_0(y_0)\in U\) and \(Q=G_0(z_0)\in V\)
must satisfy \(P+Q=0\) (the inactive coordinate determines
the scalar \(w=-P_a=Q_a\)). Thus for a pair the shared mark
cost is \(\gamma=\dim(U+V)\), not \(\dim(U+V)+1\).
The ordinary old rank-stratum cost is still four for both
nonzero and two for one nonzero, and ranks 1 and 2 remain
excluded, by the companion proof (its argument does not
require \(D_u,D_v\) to be different). The needed ordinary thresholds, including the rank-two incidence cutoff, follow from \(r_0>b+c-2\). If \(s=c-b\), then
\[
r_0-(b+c-2)=(a/2-2)(b-a)+(a-2)(a-4)/4+(a/4-1)s+J/4>0.
\]
Here \(a\ge4\), and in the fixed chart \(t=a-1\ge3\) is enough for the three inactive ordinary modes; no larger dimension is required.

Write \(z=\operatorname{codim}(U+V)\), and \(d,e\) for the
coranks of \(F_0,G_0\). For both nonzero, the pair gains
a Grassmann codimension at least \(q=z(a-d-e+z)\) by
intersection of \(U^\perp\) and \(V^\perp\).
Let \(Q_i=F_0(Y_i)+G_0(Z_i)\); the output vectors vary freely
in \(U+V\) for each \(i\). Homogeneous test kernel sequences
are exactly affine sequences in \(u_i\) in the active
coordinates, and can contain one further inactive mode,
because
\((u-u_a)^{-1}\langle1,u,u^2\rangle\) is a three-dimensional
space containing the two-dimensional affine sequence space.
Equivalently, quotient by the common affine sequence space;
the only extra direction is the product of this one
remaining scalar mode and the inactive coordinate vector.
The additional intersection with \((U+V)^t\) has dimension
at most one; therefore the test rank is at least
\[
 (\mathcal A+1)-(a-3)z .
\]
Projecting away \(\operatorname{im}L\) loses at most \(\ell\),
uniformly for the fixed old and shared data. Put
\(D_0=d(b-a+d)+e(c-a+e)\),
\(\nu_0=a(b+c)-4r+2-a\).
The projective stratum of pairs after the shared constraints
has dimension at most
\(\nu_0+1+z-D_0-q\), by counting \(r-1\) old triples.
Thus its dimension minus projected tilt rank is at most
\[
  \nu_0-\mathcal A +\ell+z-D_0+(a-3)z-q .
\]
Since \((a-3)z-q=z(d+e-z-3)\le de\), \(z+de\le D_0\)
(the latter follows from \(z\le d,e\)), and
\(\mathcal A-\nu_0=4r_0-a(b+c-a+2)=J\), the pair
projective dimension minus projected tilt rank is at most
\(\ell-J\).

In a single sector of rank \(k\), the shared mark costs \(k\),
the tilt rank is at least \(k(a-3)-1-\ell\), and its
projective stratum has dimension at most
\(k(a+b-k)-2r_0-k-1\) or the analog with \(c\).
Thus its dimension minus projected tilt rank is at most
\(k(c+2-k)-2(r_0+1)+2+\ell\). In fact
\[
    2(r_0+1)-k(c+2-k)>\min(a,J)+1 .
\]
To see this, put \(s=c-b\), \(\delta=a-s-2>0\).
If \(c\ge2a-2\), use the maximum \(a(c+2-a)\); then the
left gap is at least \(a\delta/2+J/2+2\).
If \(c<2a-2\), put \(m=(c+2)/2\), so \(a,b\ge m\)
and \(a+b=2m+\delta\). Hence \(ab\ge m(m+\delta)\),
\(m\ge a-\delta/2\), and
\[
 ab-a\delta/2-m^2\ge\delta(m-a/2)
       \ge\delta(a-\delta)/2\ge(a-1)/2.
\]
Apply \(2(r_0+1)=ab-a\delta/2+J/2+2\) and the
parabola maximum \(m^2\). Since \(\ell\le a-1\), these
single-sector strata are empty for generic tilts if \(J\ge a\);
if \(J<a\), their projective residual dimension is at most
\(\ell-J\), by the strict inequality and integrality.

All dimension statements here are incidence estimates over
fixed rank strata with free literal tilt vectors. The
data-dependent space \(\operatorname{im}L\) only costs
the stated uniform dimension. There are finitely many
strata. Projectivized zero-old-restriction residual thus
has dimension at most \(\ell-J\) if nonempty; its vector
dimension is at most \(\max(0,\ell-J+1)\). If
\(T_0=F_0=G_0=0\), the shared equations force \(w=0\), so
no unchecked new-new variable survives. The image in
\(\mathcal C_{\rm old}\) has vector dimension at most
\(\nu-h_{\rm rad}\) because it vanishes on the shared
full old radial. For \(h_{\rm rad}>0\), add the two
bounds using \(\ell\le h_{\rm rad}-1\) to obtain the
claimed \(\nu-\min(h_{\rm rad},J)\).
For \(\nu=h_{\rm rad}=0\), \(\ell=0\) and \(J>0\), so
the same pair and single-sector dimensions give zero
residual without invoking the \(\ell\le h_{\rm rad}-1\)
bound.

## The generic old radial image cannot have rank one if nu≥2

The inequality \(h_{\rm rad}\ge\min(\nu,2)\) requires
no expected independence hypothesis. For two independent
old trilinear conormals, suppose their contractions in
\(A^*\) were collinear for every \(y_0,z_0\).
Their vectors are bihomogeneous of bidegree \((1,1)\)
over the polynomial UFD in the \(y,z\) variables.
Factoring out the greatest common divisor from one vector,
the other must be a polynomial multiple of the same
primitive vector: write a rational multiple in coprime
numerator-denominator form and use the primitive gcd.
By multihomogeneity, the common vector has bidegree
\((0,0),(1,0),(0,1)\), or \((1,1)\). The last forces
constant multiples and contradicts independence.
The other cases make the first tensor a rank-one
flattening along A, C, or B respectively.
No nonzero old conormal has any rank-one flattening:
at most one hyperplane's worth of full-spark generic
marks (at most \(\dim(\text{axis})-1\)) kill its first
factor, and outside these indices the first arms in
the other two factors force the corresponding matrix
to vanish on a full-span list along either remaining
axis. The count \(r_0>b+c-2\) was established above.
This excludes generic radial rank one for a
subspace of dimension at least two.

## Uniform seed-free short-third critical tail

Fix \(a\ge4,\ s=c-b\in[1,a-3]\) and the parity of b.
Let \(b_0=a\) or \(a+1\) of that parity, and choose the
unique \(J\in\{1,2,3,4\}\) such that
\[
 r_0(b)=(a(b+c-a+2)+J)/4\in\mathbb Z.
\]
This congruence is constant as \(b\to b+2\). The budget
increases by exactly a in that step. From any initial
conormal dimension \(\nu_0\le a b_0(b_0+s)\), the theorem
gives zero after \(\lceil\nu_0/\min(2,J)\rceil\) steps.
This requires no proof work on the initial rank.

Put \(D=a+s-2,\delta=a-s-2\), and
\(\lambda(b)=ab/2-a\delta/4\). The real critical rank is
\(\lambda(b)+aD\delta/[4(2b+D)]\), while
\(r_0(b)=\lambda(b)+J/4\) is the least integer strictly
greater than \(\lambda(b)\). Hence the chosen budget is
exactly critical as soon as \(2b+D\ge aD\delta/J\).
For a simple uniform bound, \(a b_0(b_0+s)\le 2a^3-2a\),
so \(b\ge4a^3\) guarantees both sufficient iterations
and the critical arithmetic. This is entirely unconditional
for \(a\ge4\) and all admissible s.

An optional independent input gives a sharper result:
if \(J=1\) or 2 and \(r_0(b_0)\le
a\lfloor a^2/(3a-2)\rfloor\), the Abo--Ottaviani--Peterson
Theorem 5.2(i) gives literal independence in the square
a×a×a. Its embedding into the starting larger spaces
keeps independence: old pair arms give disjoint new
strips of independent radial pairs (as follows already
from independence of all old tangent spaces). The expected
deficit at the starting budget then propagates exactly:
it decreases by J in each two-width step, and our theorem
decreases actual deficiency by at least J until zero.
Consequently this range is proved throughout the whole
final critical plateau, including its first width.
Source: https://arxiv.org/pdf/math/0607191.

What remains: moderate-width short-third formats not
covered by this theorem or prior work, and long-third
formats outside other current results. At a general
true +a−1 breakpoint set \(r_0=r_{\rm crit}-1\);
the reduction is valid with \(J=d_0+\sigma'\) and removes
at least \(\min(\nu,J,2)\) dimensions, but \(\nu\) can
be larger. Full unrestricted H3 is not claimed. A full
complex tangent rank witness gives the official integer
grid by the usual nonzero maximal minor of degree at
most twice the ambient dimension.
