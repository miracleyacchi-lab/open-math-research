# Genuine shared-owner reduction at the short-third +a−1 critical breakpoint

**M partial, independently audited; not an all-rank H3 proof.** Let
\(a\ge10\), \(a\le b<c<a+b-2\), \(r=\lceil abc/(a+b+c-2)\rceil\), and
suppose the critical rank at \((a,b+2,c+2)\) is \(r+a-1\). Write
\(\nu\) for the actual generic old conormal dimension at \(r-1\) labels.
The new generic conormal dimension is at most \(\max(0,\nu-1)\). More precisely,
one genuine shared-owner degeneration and literal new-label first
derivatives leave an explicitly defined obstruction space injecting
by restriction into the old conormal. All zero-restriction conormals
are eliminated, with no rank conditions. The nonzero old conormal
branch remains open. The proof does not assume \(\nu\) has its
expected value.

## Exact base configuration and cross equations

Put \(t=a-1\), and choose two distinct-coordinate sequences \(u_i,v_i\)
for \(1\le i\le a\), general enough that the \(t\times4\) evaluation
matrix with columns \(1,u,v,uv\) on the first \(t\) labels has rank four.
The old spaces are \(B,C\); enlarge each by two dimensions.
Take \(r-1\) generic old labels in \(A\otimes B\otimes C\) and \(t\)
pure new labels \((e_j,y'_j,z'_j)\), where
\(y'_j=(1,u_j),z'_j=(1,v_j)\), \(1\le j\le t\).
The final single label is the actual shared mark
\[
    (e_a,y_0+y'_a,z_0+z'_a)
\]
with \(y_0,z_0\) free generic old vectors. This is exactly
\((r-1)+(a-1)+1=r+a-1\) labels. The new-new diagonal is already
filled by the pure new labels: the active row's matrix tangent and
one other ordinary matrix span its four entries, and the inactive
row sees the \(t\) ordinary full-rank samples.

For a base conormal denote its old diagonal by \(T_0\), its
old-\(B\)/new-\(C\) sector by \(F\), and its other cross sector by
\(G\). Write \(T_{0,j}(y,z)=T_0(e_j,y,z)\),
\(m_j(Y)=Y_2-u_jY_1\), and \(\ell_j(Z)=Z_2-v_jZ_1\).
Pure new arms give, for \(j<a\),
\[
   F(e_j,y,Z)=f_j(y)\ell_j(Z),\quad
   G(e_j,Y,z)=m_j(Y)g_j(z).
\]
The shared owner's old \(B,C\) arms give
\[
\begin{split}
 F(e_a,y,Z)&=f_a(y)\ell_a(Z)-T_{0,a}(y,z_0) Z_1,\\
 G(e_a,Y,z)&=m_a(Y)g_a(z)-Y_1T_{0,a}(y_0,z).
\end{split}
\]
The shared new \(B,C\) arms and first-factor arms give
\[
 f_a(y_0)=g_a(z_0)=T_{0,a}(y_0,z_0)=0,\qquad
 T_{0,j}(y_0,z_0)+(v_a-v_j)f_j(y_0)+(u_a-u_j)g_j(z_0)=0
 \quad (j<a).
\]
This is exact (one of the shared first-factor equations is
redundant). The old \(r-1\) labels impose that \(T_0\) is their
literal conormal, together with \(F(x_i,y_i,-)=0\),
\(G(x_i,-,z_i)=0\). These equalities are also sufficient for
a base conormal: every literal tangent arm is one of the listed
tests. In particular, if \(T_0=0\), let \(F_0:B\to\mathbb C^a\)
and \(G_0:C\to\mathbb C^a\) have coordinates \(f_j,g_j\).
The ordinary old labels impose the same two independent paired
equations per sector as the known two-width lift, using the fixed
diagonals \(D_v,D_u\).

## The literal new-label derivative interface, including T0≠0

Hold old and shared labels fixed. Tilt each pure new label \(i\)
toward old vectors \(dY_i,dZ_i\). At active row \(j<a\), the
ordinary arms at indices \(i\ne j\), paired with coefficients
\(\alpha_i\) with
\(\sum\alpha_i(u_i-u_j)(v_i-v_j)=0\), are canceled by the
pure-new owner \(j\)'s new-axis arms. Differentiating this
actual relation gives the exact equations
\[
  \frac{f_j(dY_i-dY_j)}{u_i-u_j}
  +\frac{g_j(dZ_i-dZ_j)}{v_i-v_j}=\theta_j\quad(i\ne j),
\]
where \(\theta_j\) is arbitrary and both indices are at most \(t\).
There are \(t-2\) such relation directions in each active row.
At inactive row \(a\), the actual pure-new A-arm relation
coefficients \(\alpha\) are the annihilator of \(1,u,v,uv\)
on the first \(t\) labels. Their exact differentiated equation is
\[
 \sum_i\alpha_i\{(v_i-v_a)f_a(dY_i)+(u_i-u_a)g_a(dZ_i)
                   -T_{0,a}(dY_i,z_0)-T_{0,a}(y_0,dZ_i)\}=0.
\]
There are \(t-4\) these directions. All derivations are inside the
new label's original tangent matrix; no independent receiver
rows were added. The total relation count is
\[
    \mathcal A=t(t-2)+(t-4)=a(a-3)-2.
\]

## All-rank elimination when T0=0

Use \(r_0=r-1\). Exactly as in the old two-width M lift: each
fixed rank \(k\ge2\) nonzero sector costs two per old label on the
coordinate torus. Rank one is impossible when \(r_0>c+a-3\):
its nonzero direction is either a coordinate eigenvector, in
which case all \(y_i\) (or \(z_i\)) must be in one hyperplane,
or else all indices outside that hyperplane must have their
\(x_i\) in two independent hyperplanes. Rank two is excluded
by dimension because \(2r_0\ge2(a+c-2)\). Here
\(r_0\ge abc/(a+b+c-2)-1>ab/3-1\ge c+a-3\)
for \(a\ge10\), using \(c\le b+a-3\).
If both sectors are nonzero their ranks \(k,l\ge3\).
For each fixed pair, the ordinary old data cost at least four
per triple even with shared \(x_i\): row rank at most one
of \(F_0^tx,F_0^tD_v x\) costs at least \(k-1\ge2\) (pencil
over one projective parameter), and rank zero costs \(k+1\ge4\)
on the torus (proper invariant coordinate kernel would miss it).
Rank two or one in the paired row evaluations costs that many
independent conditions on the \(y,z\) parameters. The analogous
test for \(G_0\) gives total four in every case, including
mixed ranks one and two (which pay at least five).

At the shared label the two images \(P=F_0(y_0)\in U\),
\(Q=G_0(z_0)\in V\) vary independently through the images.
Choose invertible diagonal \(D\) with entries
\(D_j=(u_a-u_j)/(v_a-v_j)\) for \(j<a\) and any nonzero \(D_a\).
The shared equations are \(P+DQ=0,\ Q_a=0\). Their cost is
\[
 \gamma=\dim(U+DV)+\eta,
 \quad \eta=1\ \text{if evaluation at coordinate a is
 nonzero on }U\cap DV,\ \eta=0\ \text{otherwise}.
\]

For rank \(k\) single-sector \(F_0\), the active row equations
are an affine sequence in \(u_i\) (including their automatic
\(i=j\) entries). The inactive row permits exactly the
four-dimensional sequence space
\((v-v_a)^{-1}\langle1,u,v,uv\rangle\), containing the common
two-dimensional affine space. Thus its tilt rank is
\(k(t-2)-2{\bf1}_{e_a\in U}\ge k(a-3)-2\).
The shared mark requires \(F_0(y_0)=0\), costing \(k\).
The single projective stratum has dimension at most
\(k(a+b-k)-2r_0-k-1\), strictly below the tilt rank because
\(k(c+2-k)\le 2r-4\). For this inequality put \(f=abc/(a+b+c-2)\).
If \(c\ge2a-2\), \(2f-a(c+2-a)=a(c+a-2)(a+b-2-c)/(a+b+c-2)>a/2\).
If \(c<2a-2\), put \(m=(c+2)/2\), \(\delta=a+b-2-c\). Then
\(a,b\ge m\), \(ab\ge m(m+\delta)\), so
\(2f-m^2\ge m\delta(2c-m)/(2c+\delta)\ge m(2c-m)/(2c+1)>4\)
for \(c\ge11\). This proves the needed parabola bound. The
single \(G_0\) case follows by swapping the two factors.

For a pair, assume \(k\ge l\) after swapping factors if needed;
\(d=a-k,e=a-l\). For the G tilt restrict \(Q_i=G_0(dZ_i)\)
to have coordinate \(i\) zero and let \(\Gamma:\mathbb C^a
\to\mathbb C^a/U\). Set \(c_{ij}=(u_i-u_j)/(v_i-v_j)\) when
\(j\ne i\) (including \(j=a\)), and set \(c_{ii}=0\).
To absorb its local outputs into the F tilt requires
\(\Gamma\operatorname{diag}(c_{ij}:j)Q_i\), as a sequence
in \(i\), to lie in affine sequences plus the two extra
inactive-row modes. This gives a quotient loss at most
\(2d+2-2{\bf1}_{e_a\in U}\): if \(e_a\in U\) the extra
modes die after \(\Gamma\). The \(F\) rank loses the complementary
\(2{\bf1}_{e_a\in U}\); hence joint tilt rank is at least
\[
 \mathcal A-\sum_{i=1}^t z_i,\qquad
 z_i=d-\operatorname{rank}(\Gamma\operatorname{diag}(c_i)
                               |_{V\cap e_i^\perp}).
\]
For \(z=\max_i z_i\), fixing one worst index incurs a
Schubert image codimension at least \(q=z(a-e-d+z-1)\)
(the signed bound suffices). Indeed
\(U^\perp\) meets the preimage of \(V^\perp+\langle e_i\rangle\)
under the singular diagonal map in dimension at least \(z\).
The preimage has dimension at most \(e+1\): the zero \(i\)
coordinate requirement removes one dimension (it excludes
\(e_i\)), then the one kernel dimension is added back.
There are finitely many worst indices. Therefore
\[
  \sum z_i-q\le (a-1)z-q=z(d+e-z)\le de.
\]

Define \(D_{\rm loss}=d(b-a+d)+e(c-a+e)\), using the
interchanged axis dimensions if applicable, and
\(\nu_0=a(b+c)-4r+2-a\). Counting ordinary triples, then
the shared mark, and projectivizing, bounds the pair
stratum dimension by
\[
   \nu_0-D_{\rm loss}-q+(a+1-\gamma).
\]
Here \(a+1-\gamma\le d+1\). For \(d\ge1\),
\(de+d+1\le d^2+e^2+\min(d,e)\le D_{\rm loss}\);
the first uses \(e\ge d\ge1\) and \(d^2+e^2-de\ge1\).
For \(d=0\), \(z=0\), and the lost shared cost is at most
one, paid by \(D_{\rm loss}\) if \(e>0\); if \(e=0\), it is zero.

Finally set \(s=c-b,\delta=a-s-2,D'=a+s-2,S=2b+D'\).
The real rank satisfies
\[
 f(b)=ab/2-a\delta/4+aD'\delta/(4S).
\]
At the breakpoint, with \(\rho=f(b)-(r-1)>0\),
\(f(b+2)\le r+a-1\) forces
\(\rho\le aD'\delta/[S(S+4)]\). Let \(d_0=S\rho\), the
expected deficit for the old \(r-1\) labels. Substitution gives
\[
 \nu_0+d_0-\mathcal A=\rho(S+4)-aD'\delta/S\le0.
\]
Since \(d_0>0\), the projective stratum dimension is consequently
strictly less than its tilt rank. Generic old marks, the shared
old factors, and generic literal tilts eliminate every
nonzero F/G with \(T_0=0\). Neither \(\nu=d_0\) nor a
global general-position statement about an old conormal
was used.

## Exact reduction and remaining condition

The actual first kernel-to-cokernel map for the tilt includes
all the displayed new-only relations. After imposing their
tests on the explicit base conormal, restriction to \(T_0\)
is injective, and its image lies in \(T_0(e_a,y_0,z_0)=0\).
When \(\nu>0\), this is one genuine condition on the old
conormal: after fixing generic old data, choose a generic first basis
and generic \(y_0,z_0\); any fixed nonzero old conormal defines a
nonzero trilinear evaluation. Equivalently, if a fixed \(e_a\)
failed generically, \(\mathrm{GL}(A)\) symmetry would give dense
open failure for every basis direction, forcing all old conormals
to vanish. Thus the remaining space has dimension at most
\(\max(0,\nu-1)\). A matrix block reduction lifting a base
maximal minor and a derivative minor implies the generic
new literal tangent corank is at most that remaining dimension.
For given old marks and tilts, it is enough to test the finite
linear system stated above involving \(T_0\) and the two cross
sectors. Its uniform injectivity for \(T_0\ne0\) is not proven
here. The potential \(d_0\)-dimensional branch cannot be
dismissed merely by comparing the number of tests with the
expected count, nor by treating its inhomogeneous cross
sectors as independent generic maps.
