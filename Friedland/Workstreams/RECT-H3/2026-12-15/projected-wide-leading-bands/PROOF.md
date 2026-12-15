# Arbitrary leading index with a linear short-axis gate at sufficient width

**M.** In strict rectangular H3 suppose \(E=nL+Y\), \(n\ge2\), \(2\le Y\le a+n-1\), and
\[
                  a\ge 2n+2,\qquad b\ge 100a^2(n+Y)^2.
\]
Then the literal critical tangent sum is full and there is a witness on the prescribed integer grid for **every** critical \(c\) in the stated band. This permits fixed \(a=2n+2\) and residual offset growing with \(n\); it does not require a short axis proportional to \(nY\). It concerns the stated eventual wide domain, not all of H3.

## Every width-tail format has a wholly assigned budget

Let \(N=a-2,\ M=a-n,\ K=r-nc,\ P=c-K\), so \(L=b+N,\ r=Mb-nN-Y\). The critical ceiling gives \(K\ge Yr/E>0\) and the exact identity
\[
       YM/n-Yr/E=\frac{aY(nN+Y)}{nE}.
\]
The size bound makes \(E>aY(nN+Y)\). Therefore the gap is less than \(1/n\); since \(K\) is integral and \(YM/n\) has denominator dividing \(n\), \(K\ge YM/n>Y\). The strict lower ceiling inequality also gives
\[
      K < \frac{r(Y+1)+nL}{nL+Y+1}<\frac{M(Y+1)}n+1.
\]
Together with \(r\ge Mb/2>(3n+1)(M(Y+1)/n+1)\) these imply \(P>2K\). Thus \(K\ge3\) and every balanced bin has at least two recipients. For \(h=\lceil P/K\rceil\), using \(c=(r-K)/n\),
\[
    Yh < Y(P/K+1)\le b-\frac{nN+Y}{M}-\frac Yn < b-n .
\]
The last strict inequality follows from \(N\ge M\) and \(Y>0\). Consequently \(Yh\le b-n-1\le L-Y\), because \(Y\le N+n+1\). In particular there is no overflow **in this wide domain**. The Dirac nonadjacent cyclic permutation of all receivers exists: their bins are independent classes, largest size at most \(P/K+1\le P/2\). Thus each receiver's predecessor is outside its bin.

## Projected principal-component replacement

Use \(P\) groups of \(n\) actual labels and \(K\) groups of \(s=n+1\) labels on the \(c\) third axes. A receiver's \(n\)-label source sends the \(n(n-1)\) literal ordered cross cells to its successor using distinct moving scalar weights. These are the exact local pairwise overlap relations of the \(n\) owner arms, as in the leading-band theorem. The crossed cells reduce the ordinary receiver conormal to dimension \(Y\). Large sources have full initial image in the radial quotient, since \(L-Y\ge n(n+1)\).

For a bin with \(k\le h\) recipients use \(f=2nk+s\) generic fixed marks: own grouped labels, distinct external predecessor groups, and its source's \(s\) marks. Let \(S_j\) be the fixed inverse system of a single receiver: vanishing on the full two \(n\)-owner axes, the predecessor \(n\times n\) Cartesian grid, and all \(f\) radials. It has dimension \(r-f+Y\). Indeed outside the owner and predecessor labels the remaining \(f-2n\) ordinary products are independent after quotienting by the owner axes and grid. For a simultaneously prescribed full source \(s\times s\) grid, its distinct second support is independent of the predecessor second support, and the residual scattered products are again independent. All needed cell/radial counts, including after one test-pivot projection, fit the bound
\[
   f+n^2+s^2 <(a-n-1)(b-n-1).
\]
For clarity, \(f\le nb+s\) because \(Y\ge2\) and \(k<b/Y\); at the smallest \(a=2n+2\) the displayed area is \((n+1)(b-n-1)\), giving the strict inequality by the width bound. The finite labelled second support counts, and \(f<r\), also follow from that bound and \(r\ge Mb/2\) (or directly \(r-f\ge (M-n)b-nN-Y-s>0\)). All rank-sampling arguments here use spans of actual generic products.

In the owner quotient the only rank-one points of the defining span of \(S_j\) are the individual scattered atoms and the rank-one products of the predecessor grid. To see this, with at least two atoms of independent first vectors project off the predecessor second axes: the projected second matrix has rank at least two. For a support of size at least the first quotient dimension, fix full-row-rank generic first vectors and nonzero coefficients, let the atom seconds vary surjectively in the matrix quotient, and compare the rank-one codimension \((a-n-1)(b-n-1)\) with at most \(f-2n-1+n^2\) coefficient and structured choices. The strict area bound excludes each such support; there are finitely many. A single atom is transverse to the grid on both sides, so its off-grid corner and the two off-diagonal pieces determine the grid corner uniquely in rank one. This proves the classification.

Therefore, on the first projective factor away from the projected owner, grid and atom supports, evaluation of \(S_j\) has image the annihilator of its \(n\) owner second axes, dimension \(b-n\). The removed supports have first vector dimension at most \(2n\) and codimension at least two by \(a\ge2n+2\). Two ordinary evaluation images sum to the full second dual because the owner \(n\)-planes are disjoint. Choose \(Y\) independent general sections per receiver, \(t=Yk\le b-n-1\). A relation with projective coefficients using at least two distinct families imposes \(b\) independent equations at each ordinary first point, against coefficient dimension at most \(t-1\). A single-family relation imposes \(b-n\) against coefficient dimension at most \(Y-1\). In both cases the codimension is at least two. Incidence and generic fibers show that the \(t\) evaluation rows have full rank off a codimension-two subset of the first projective factor. Their common zero scheme there is a projective bundle; call its integral closure \(X\). A bilinear form vanishing on \(X\) is a unique row combination on the full-rank open. The coefficients are regular scalar functions there by minors, extend across codimension two on projective space, and must be constant. Hence the exact vanishing span is the chosen \(t\)-space \(D\). No integrality of the full common zero scheme is presumed.

## Actual common-extension finish

At any source owner pivot or distinct ordinary receiver pivot, restrict the first and second arms, then quotient by the owner stacks and the test pivot lines to fit all remaining fixed equations. The area bound above gives exactly \(L-2n\) available directions on the radial-zero jet. Omit the test radial (already zero) when projecting an actual fixed mark. All predecessors of this bin are external, so there is no exceptional receiver-pivot projection. Two families' allowed jet spaces sum to \(L\) by disjoint owner stacks modulo the pivot. Hall–Rado, \(Y\le L-2n\) and \(t\le L-Y\), give injective restrictions of \(D\) at the stationary source and the first moving pivot, and of the other families at each receiver's own pivot; thus \(D\cap T_j^\perp\) is the selected \(Y\)-space in each genuine \(S_j\).

Give the source's \(s\) owners distinct scalar weights, the last zero, toward each regular target. The crossed compatibility cells for its true common bilinear extension are precisely the \(s(s-1)\) ordered overlaps, not independent surrogate derivative rows. Each column can freely prescribe these entries by the full source grid quotient above: the nonzero weight differences only scale the entries. Thus compatibility rank is \(\min(t,s(s-1))\) on a nonempty open. With injective first-mover restrictions, its allowable extension dimension is at most
\[
         ab-\big[sL-s(s-2)\big]+t-\min(t,s(s-1))\le r-s.
\]
If \(t\le s(s-1)\), the last inequality is \(L-Y\ge s(s-1)\); otherwise it is \(t\le L-Y\). The \(f-s\) exterior fixed marks impose independent constraints already on the homogeneous source annihilator after deleting its \(s\) axes (that quotient is no smaller than the area paid above). The remaining extension space has dimension at most \(r-f\), and meets \(D\) trivially by stationary independence. Since product points of integral \(X\) span precisely \(D^\perp\), a common generic list of \(r-f\) such points kills that extension and cuts each full actual \(S_j\) to its exact chosen \(Y\)-space. The open for every condition intersects on the single \(X^{r-f}\), and the full radial list can be independent because its \(f\) fixed generic products are already independent and \(\dim D^\perp\ge r\).

Each bin therefore supplies a nonempty actual rank-open in the same unrestricted raw factors and the prescribed graph. The finite intersection of these opens makes the genuine common-extension system injective, hence the true projected first derivative onto. The standard deformation minor and integer-grid interpolation finish. The width and offset assumptions are essential to this proof; their complements are not declared defective or closed.
