# The adjacent E=2b−1 layer via private pivots and a simultaneous broadcast

**M.** In strict rectangular H3 set \(n=a-2,\ L=b+n,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r\). Assume
\[
    n\ge3,\qquad E=2b-1,\qquad N=b-1\ge3n,\qquad
    1\le\mu:=2c-r-n^2\le\lfloor n/2\rfloor .
\]
Then the ordinary critical tangent sum is full and the original integer-grid witness exists. Together with the earlier \(\mu=0\) layer this gives **all** corresponding \(c\) for \(a\ge5,\ b\ge a^2,\ E=2b-1\), without an exceptional parity or top endpoint.

We use the actual middle-axis quotient and simultaneous first jet of [shared-source-two-b-layer/PROOF.md](../shared-source-two-b-layer/PROOF.md), checked at main 2ec6d5e2a581df811abdd78549645d220c55aa46. All forms below take third vectors to first covectors. We work over \(\mathbb C\) and all generic choices are intersections of finitely many nonempty opens in irreducible factor spaces.

## The true tall derivative

Use \(N\) short groups of \(n\) labels, and one tall group of \(n+1\) labels. These have total \(r=nb+1\). On short groups use the cyclic routing: each sends its first \(n-1\) owners to the next \(n-1\) short groups, one each. In the tall group keep one owner stationary, route \(n-1\) distinct pivots to \(n-1\) distinct private short receivers, and perturb the final pivot \(p\) toward the sum of all other short coordinates. All moves use the same parameter.

The initial tall conormal is zero. A dual annihilator of the simultaneous first derivative on the old kernel consists of short conormals \(F_j\) in the two-dimensional first supports \(P_j\) annihilating their own \(n\) first marks. All forms vanish radially on every label. From the cited whole-source argument \(F_j\) vanishes on all \(n^2\) third marks of its length-\(n\) window of short groups ending at \(j\). There is **one** tall extension \(G\) vanishing on the stationary tangent, agreeing on each private pivot tangent with its destination \(F_j\), and on the broadcast pivot tangent with the sum of the nonprivate \(F_j\). This follows by factoring the restrictions through the summation map, exactly as for a single target; replacing that target by a fixed sum gives this genuine linear combination, with no added copies of the donor space.

At each private pivot \(i\), \(Gz_i=F_jz_i\) lies in \(P_j\), annihilated by the stationary first mark and by \(x_i\) (radial), hence is zero. Thus \(G\) kills the \(n\) tall third marks other than \(z_p\). Each private \(F_j\) kills these same \(n\) marks: use \(x_i^tF_j=x_i^tG\) and the radial equation at every other such mark, with independent restrictions on \(P_j\); the pivot mark was already killed. Now \(2c\le r+n^2+n\), so the remaining generic radial products kill the private conormals by the two-dimensional quotient test of the cited proof. Explicitly, if the \(n^2+n\) roots span the third space this is immediate; otherwise the residual dimensional requirement is \(r-n^2-n\ge2(c-n^2-n)\), with all other projected pairs generic. Consequently \(G\) is supported on the two-plane \(P_*\) annihilating all \(n\) tall first marks other than \(x_p\). The remaining \(K=N-n+1\) receivers obey
\[
                    x_p^tG=\sum_{j\ {\rm nonprivate}} x_p^tF_j .                 \tag{1}
\]
Their own supports, the forced third zeros, all radial tests and (1) form a *necessary* reduced homogeneous system. It suffices to exhibit an injective specialization of this reduced system; this is open in the original factor family on the support-rank charts, and can be intersected with all earlier generic opens. We do not require the earlier private eliminations to be valid at the special third marks below.

## Disjoint evaluation components

When \(\mu\ge2\), take \(\mu\) components. In each short group assign \(d_i\) labels to component \(i\), with \(\sum d_i=n\), \(2\le d_i\le n-1\); this is possible by \(2\mu\le n\). Give each component parameter \(s_i=1\). When \(\mu=1\), take two components with \((d_1,d_2)=(2,n-2)\), \((s_1,s_2)=(1,0)\). In both cases \(\sum s_i=\mu\). Put the broadcast label in component 1 and write \(\delta_i=\mathbf1_{i=1}\).

Distribute the \(n+1\) tall labels in counts \(\lambda_i\), with
\[
  \lambda_i\equiv d_i(n-N)+s_i\pmod2,\qquad
  \lambda_i\ge1,\qquad \lambda_1\ge3 .
\]
For \(\mu=1\) take \(3,n-2\), which have the required parities since \(n^2+\mu\equiv r\pmod2\) and \(r=nN+n+1\). For \(\mu\ge2\) use the smallest positive count of each parity and add two to the first count. If \(2\mu\le n-1\) this costs at most \(2\mu+2\le n+1\). If \(2\mu=n\), all \(d_i=2\) and each count is odd, so the cost is \(\mu+2\le n+1\). The leftover is even by the same parity identity, and can all be placed in component 1.

For one component suppress its subscript and put
\[
 m=dN+\lambda,\qquad C_0=(m+nd+s)/2 .
\]
The \(m\) labels in that component have third marks the Vandermonde columns of degree \(<C_0\) at distinct nodes \(t_l\) in their own coordinate summand. This is possible since \(N\ge3n\), so \(m\ge C_0\), and \(\sum C_0=(r+n^2+\mu)/2=c\). In particular a form is a list of vector polynomials in the separate components. Projection by \(x_p\) in (1) decouples over these components.

Each short form in this component has \(nd\) forced zeros (all short marks in its window). Divide by their monic product. The two scalar polynomials remaining have degree \(<D_0=C_0-nd\), with \(m-nd=2D_0-s\) radial equations at the other labels. For generic first marks and support the rank is maximal: the other first marks project freely, and splitting the radial evaluations between the two coordinates witnesses this. Thus the space is zero for \(s=0\) and a line for \(s=1\).

The tall form has \(\lambda-\delta\) forced stationary or private zeros, and the same count gives dimension
\[
                    B=nd+s-\lambda+\delta
\]
when this is nonnegative, otherwise zero. In fact the count is \(2(C_0-\lambda+\delta)-(m-\lambda+\delta)\), and only non-forced marks enter the remaining independent radial test. Projection by \(x_p\) is injective on the tall solutions: if the projection vanishes then its values lie on one line in \(P_*\), so radial evaluation forces zero at all \(dN\) short labels. Together with the \(\lambda-\delta\) roots this suffices as \(m-\delta\ge C_0\). For \(s=0\), (1) therefore already kills this component. For \(s=1\), \(B\ge0\) since \(d\ge2,\lambda\le n+1\). We prove independence of the short projected lines modulo this entire tall image.

## Every projected short line varies over a spanning family

Fix a component with \(s=1\). For a given receiver \(j\), write \(P(t)\) for its product of the \(nd\) forced roots. The projected scalar line lies in
\[
 V_j=\{\,u(t):\deg u<C_0,\quad u|_{\rm window}=0,\quad u(t_p)=0\ \text{if }\delta=1\,\}.
\]
Fix the first marks in this component, all the tall first marks and the nodes. The support of this short group must annihilate its own \(d\) first marks already fixed, but any two-plane in their annihilator is attainable by varying its other \(n-d\) first marks. This uses \(d\le n-1\). These still-free sets of first marks are disjoint for the different receivers. The tall image in (1) is fixed by the data already fixed.

We show that, for generic fixed data, the projected lines as that one plane varies span \(V_j\). Choose independent covectors \(f_0,f_1,g\) killing the \(d\) own marks and normalized by \(f_0(x_p)=1,\ f_1(x_p)=g(x_p)=0\); the dimension is \(a-d\ge3\). Use the planes spanned by \(f_0+\tau f_1,g\), with scalar parameter \(\tau\). After dividing by \(P\), write the form as \((f_0+\tau f_1)u+gv\). Its projection is \(u\), and the non-pivot radial equations read \(v(t_l)=D_l(\tau)u(t_l)\) with affine slopes \(D_l(\tau)=-(f_0+\tau f_1)(x_l)/g(x_l)\). Conditional on the own first marks and \(x_p\), the other nonroot, non-pivot first marks are free for a witness to this one spanning assertion.

If \(\delta=0\), specialize the \(2D_0-1\) nonroot nodes to the roots of \(t^{2D_0-1}=1\), and prescribe \(D_l(\tau)=t_l^{D_0-1}+\tau t_l^{D_0}\). This is possible by the three independent covectors. Code membership of \(v\) says precisely that the coefficients of degree \(D_0,\ldots,2D_0-2\) in the product modulo \(t^{2D_0-1}-1\) vanish. These equations are
\[
                       u_{h+1}+\tau u_h=0,\qquad 0\le h<D_0-1 .
\]
Thus \(u\) is the single line with coefficients proportional to \(1,-\tau,\ldots,(-\tau)^{D_0-1}\), spanning all degrees \(<D_0\) as \(\tau\) varies.

If \(\delta=1\), the pivot equation is \(u(t_p)=0\), so write \(u=(t-t_p)\widetilde u\). Use the \(2D_0-2\) other nonroot nodes as roots of \(t^{2D_0-2}=1\), with \(t_p\) distinct from these, and choose slopes \((t_l^{D_0-1}+\tau t_l^{D_0})/(t_l-t_p)\). Now the tests in degrees \(D_0,\ldots,2D_0-3\) yield \(\widetilde u_{h+1}+\tau\widetilde u_h=0\) for \(0\le h<D_0-2\), giving the full span with the pivot zero. The value of \(v(t_p)\) is unrestricted by the pivot equation, as required. In both cases \(v\) is uniquely recovered by interpolation.

These tests give nonzero minors using finitely many plane choices. The choices can be expressed on ordinary Grassmann charts, so spanning holds on a nonempty open of the fixed data, not merely at these roots. The fixed-data opens for every receiver intersect, because they are individually nonempty on one irreducible space of component and tall first marks and nodes. For that component the short lines can now vary independently inside their spanning families by the unassigned own first marks. No independence between components is being assumed.

## Hall rank after projecting out the tall form

Remove the common pivot factor if present, so the ambient scalar polynomial space has dimension \(C'=C_0-\delta\ge2nd\). The subspace \(V_j\) is now cut out by the \(nd\) evaluations in its window. Any two such sets have union of size at most \(2nd\), hence independent evaluations. Consequently the sum of the \(V_j\) over any \(k\) distinct windows has codimension equal to the number of their common roots: in the dual, intersections of evaluation spans equal spans of intersections by independence, iterated since the intermediate common set is contained in the first set. The common roots number at most \(d\max(0,n-k+1)\); if they have any shared group, unwrap the cyclic windows containing that group (possible since \(N\ge3n\)) and use their \(k\) distinct endpoints.

After factoring out the tall image, this sum has dimension at least
\[
 C'-B-d\max(0,n-k+1).
\]
Here
\[
 C'-B-K=\big((d-2)(N-n)+3\lambda-3-4\delta\big)/2\ge0
\]
by the allocation, and \(C'-B-nd\ge1\) since
\(C'-B-nd=(d(N-3n)+3\lambda-1-4\delta)/2\ge1\).
For \(k\le n\) the dimension bound is therefore at least \(1+d(k-1)\ge k\); for \(k>n\) it is at least \(K\ge k\). The linear Hall–Rado theorem gives independent representatives in the quotient. The same holds for our actual projected lines: a nonzero alternating minor on representatives in their spans is multilinear, so it is nonzero on some tuple from the spanning families themselves. Thus (1) annihilates all short scalars and then the tall form on this component.

Each component injectivity is an open condition on the **same** unrestricted first marks and component nodes. The separate component witnesses just proved therefore coexist. The reduced system is injective, hence the simultaneous first derivative onto the old cokernel is surjective. The usual leading determinant argument for the true tangent map and integer-grid interpolation of a full ordinary minor of degree at most \(2abc\) finish the proof.

Finally the critical lower endpoint gives \(2c>nL\) and hence \(\mu\ge0\). The upper endpoint gives
\[
 \mu\le\frac{nb+(n+1)^2}{2b-1}
      =\frac n2+\frac{2(n+1)^2+n}{2(2b-1)}.
\]
For \(b\ge(n+2)^2\) the last term is strictly below \(1/2\) and \(N\ge3n\). Thus \(\mu\le\lfloor n/2\rfloor\), yielding the asserted whole-layer corollary. The argument does not cover arbitrary \(E\), or the remaining small widths with \(\mu>n/2\).
