# A split-pencil critical-rank range with arbitrary many pencils

This proof concerns the actual three-arm Segre tangent map. It does not claim that every local dimension bound in the older construction suffices, or that it settles the entire H3 range. Write
\[
L=a+b-2,\quad r=\lceil abc/(L+c)\rceil,\quad E=ab-r.
\]
Assume the strict H3 hypotheses. Take integers \(u\ge3\), \(q\ge0\), \(s\ge0\) with
\[
 a\ne u,\quad a+u-1=q+2,\quad b=u+s(q+1),\quad E=(s+1)(q+2).
\]
Then the exact bounded-grid H3 conclusion holds. For example, take \(s=1\) to cover \(E=L+2\), \(a+b\) even, \(b\ge a+4\), \(b\ne 3a-2\). More generally if \(d=E-L>0\) divides \(E\), set \(q+2=E/d, s=d-1, u=E/d-a+1\). Check \(u\ge3\) and \(u\ne a\). No aspect ratio bound or fixed upper bound on \(s\) is asserted aside from those explicit tests.

## 1. Split radial quotient

Decompose the second axis into a core of dimension \(u\) and \(s\) pencil blocks of dimension \(p=q+1\). Take \((a-1)(u-1)\) pair labels supported in the core. Use the nodal direct sum witness of the preceding wave, transposed if \(u<a\): at any specified \(k\le a+u-1\) labels, the forms annihilating all radial products and both tangent arms at that label constitute a direct sum. The nodal proof uses a cyclic successor on \(\max(a,u)-1\ge3\) nodes. The case \(\min(a,u)=3\) is allowed because the nodal coefficient list still contains the rows \(i=0,1\). The inequality \(a\ne u\) provides enough distinct evaluation nodes for the required Vandermonde test.

On each pencil block let \(\lambda_j=j+1\) for \(0\le j<p\). For each column \(j\), impose the radial equations from the pairs \((e_1-\lambda_j e_0,e_j)\) and \((e_i,e_j)\) for every first-factor row \(i\ge3\). Impose also the pairs \((e_2,e_j-e_0)\) for \(j>0\). These are all genuine rank-one products. Their annihilator consists exactly of forms of the shape
\[
 H_j(0)=U_j,\quad H_j(1)=\lambda_j U_j,\quad
 H_j(2)=S,\quad H_j(i)=0\ (i\ge3).
\]
There are \(p(a-2)+p-1\) such radial pairs, and the quotient has dimension \(p+1=q+2\). All prescribed contact labels are put in the core in this local witness, so their second factor is zero off the core. On an exterior pencil, the extra condition for annihilating the two arms of mark \(t\) reduces to
\[
 (x_{t,0}+\lambda_j x_{t,1})U_{t,j}+x_{t,2}S_t=0\quad(0\le j<p).
\]

## 2. Simultaneous independence with one core configuration

For the pencil test specialize the marked first factors in the first three coordinates to \((t,1,t)\) at distinct positive integers \(t\). Each pencil form above is then determined by \(S_t\). If the sum of such forms over the marked labels vanishes, the conditions are
\[
 \sum_t \frac{t S_t}{t+\lambda_j}=0\quad(0\le j<p),
 \qquad \sum_t S_t=0.
\]
The last equation is the missing Cauchy row at \(\lambda=0\). Since there are at most \(p+1\) marks, clearing denominators gives a polynomial of degree at most one less than that number, with at least that many distinct roots. It is zero. Substituting \(X=-t\) gives \(tS_t=0\) for every label, so all forms on that pencil vanish. Precisely, the numerator is \(\sum_t t S_t\prod_{z\ne t}(X+z)\), and evaluating at \(-t\) leaves a nonzero product multiplying \(tS_t\).

The core and pencil tests are independent *nonempty polynomial-open conditions on the same core parameter space*. The core test uses actual core pair configurations, and the pencil test uses only the first factors of the marked labels. Taking their finite conjunction gives one configuration. There is no claim that the explicit first factors used for the Cauchy test would themselves already make the core test pass. Every pencil has identical form, so this same configuration works on all \(s\) pencil blocks. Now a relation among the normal forms on the whole second axis restricts independently to the core and the pencil blocks. The restrictions all vanish, hence each form in the relation vanishes.

The result was witnessed with the marked labels in the core; for any other prescribed list of at most \(q+2\) marks among the total pairs, relabel the entire list. The core contains enough labels: since \(a\ge4, u\ge3\), \((a-1)(u-1)\ge a+u-1\).

## 3. Actual critical tangent

The total number of labels is
\[
 (a-1)(u-1)+s((q+1)(a-2)+q)=ab-E=r.
\]
The arithmetic hypotheses give \(L=(s+1)(q+1)\). The ceiling inequality \(cE\le rL\) implies \(c(q+2)\le r(q+1)\), hence \(c\le(r-c)(q+1)\). Partition the \(c\) third-axis coordinates into \(r-c\) groups of at most \(q+1\) owners. Label each group with an extra donor and use the directly independent contact witness for that group. These witnesses can differ, so take the finite intersection of their polynomial rank opens to choose a single common list of actual pair factors. Assign to each owner its coordinate vector as third factor, and to each donor the negative of the sum of the owner's vectors in its group.

A trilinear form killing the actual tangent map has, for each label, a contraction along its third factor annihilating all radial products and both pair arms at that label. The contractions in every group sum to zero, so the group directness forces each contraction to vanish. The owner vectors cover the coordinate basis; this forces the whole trilinear form to be zero. Therefore the actual tangent map is surjective. The bounded-grid interpolation theorem transfers this to one common integer factor configuration on \(\{0,\ldots,2abc\}\).

## Scope of this witness

The method does not certify the odd second normal layer, the even second normal layer at the two closest axis differences, or the square-core case at full packing capacity. Outside the displayed arithmetic hypotheses, this witness is not a nonexistence theorem. The odd and equal cases need independent arguments.
