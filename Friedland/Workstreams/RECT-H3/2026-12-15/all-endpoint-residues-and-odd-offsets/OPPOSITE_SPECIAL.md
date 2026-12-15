# An actual three-dimensional receiving bus: the low rounding of E=2b+1

**M.** Put \(n=a-2\) and \(L=b+n\). For every \(a\ge7,\ b\ge9n\), take
\[
                         c=\left\lfloor\frac{nL-n-1}{2}\right\rfloor .
\]
This is an admissible strict negative-budget format, with critical rank \(r=nb-1\), \(E=2b+1\), and the actual tangent map at rank \(r\) onto. It has the original integer-grid witness. No statement about all \(c\) of the layer is made.

## Weighted whole-source lemma with two stationary marks

Keep the ordinary y-coordinate-bus quotient and dual first-jet criterion (1) of the two-b layer proof. At every source, the single dual functional \(G_g\) restricts to zero on each stationary mark’s tangent, and to the chosen receiver conormal on the corresponding pivot’s tangent. Hence the image of \(G_g:C\to A^*\) is in every hyperplane of a stationary first factor, and it kills each stationary third factor.

Suppose a source has two stationary marks and routes two distinct pivots to one receiver whose first support has dimension three. It may also route any remaining pivots to receivers with first support two. At any pivot \(i\) with receiver \(j\), \(G_g(z_i)=F_j(z_i)\) lies in the receiver support and annihilates the two stationary first marks and its own first mark. Those three covectors are independent on a three-dimensional receiving support or span the two-dimensional dual on a normal receiving support, because the three distinct marks are outside that receiver group. This is an open condition, jointly generic across the finite graph. Thus \(G_g\) kills all the third marks of its source. At either normal or special recipient \(j\), use the first-factor restrictions from its pivots for all source third marks, as well as each remaining mark's own radial equation. At a normal recipient one pivot and the tested nonpivot mark are enough to kill its evaluated form on a two-plane. At the special recipient the two pivots and the tested nonpivot mark are enough to kill it on the three-plane. Evaluations at the pivots themselves have already been killed. Thus these recipients kill the **entire** source group. Sources with only a single stationary mark and only normal recipients use the unchanged two-plane lemma. All conditions follow separately from generic independence of the relevant first factors modulo the receiver's own first span, then coexist by irreducibility.

## Allocation and residual rank

Use \(N_0=b-1\) normal groups of size \(n\) and one special group of size \(n-1\), with no outgoing pivots from the special group. Write \(r=nb-1\) for now and set
\[
 q=\max\left(0,\left\lceil\frac{3c-r-2(n-1)}{2n}\right\rceil\right).
\]
Choose \(q\) normal donors for the special receiver; each sends two pivots to it, retains two stationary marks, and may send up to \(n-4\) other pivots to distinct normal recipients different from itself. Every other normal source may send up to \(n-1\) pivots to distinct normal recipients different from itself. Require \(n-2\) normal sources per normal receiver. This graph exists whenever \(q\le N_0/3\). Indeed for any \(k\)-subset of normal recipients the capacity is the sum, over sources, of the smaller of the source out-cap and the number of allowed recipients in the subset. If \(k\le n-4\) this capacity is \(k(N_0-1)\); if \(k\ge n\) it is \(N_0(n-1)-3q\ge N_0(n-2)\). For \(k=n-3,n-2,n-1\) the capacity is at least \(q(n-4)+(N_0-q)(k-1)\ge k(n-2)\): use \(q\le N_0/3,\ N_0\ge n+1,\ n\ge5\). In the first of the three cases the gap is at least \(2n-10\); in the others it is at least \((5n+2)/3\) and \((4n-14)/3\), respectively. Integral max flow gives the arrows, using distinct pivots for all normal arrows and the reserved two special pivots.

Every normal receiver kills its own and \(n-2\) incoming groups, totaling \(n(n-1)\) third marks. Its two-dimensional first support and the other generic radials then force zero if \(2c-r\le n(n-1)\). The special receiver kills \(n-1+nq\) third marks. Its three-dimensional first support and the other generic radials force zero because \(3c-r\le2(n-1+nq)\) by definition of \(q\). In both cases if the killed marks span the third factor there is nothing further needed; otherwise the remaining radial rank is full on the quotient by generic independent products. These radial rank conditions belong to finitely many nonempty opens in the original factor space, each witnessed by freely chosen quotient coordinate pairs after fixing the prescribed first and third spans. The actual first jet therefore has no conormal; the genuine tangent rank and integer grid follow from the same polynomial-minor argument as in the two-b proof.

## Exact format gates

The formula for \(c\) gives \(nL-n-2\le2c\le nL-n-1\). These imply \(b<c<(n+1)(b-1)\) under the stated dimensions. The two ceiling endpoints for \(r=nb-1,E=2b+1\) are
\[
 nL-\frac{(n+2)L}{b+1}<2c\le nL-\frac{(n+2)L}{2b+1}.
\]
The lower strict endpoint holds since \(L>b+1\); the upper holds since \((n+2)L/(2b+1)\le n+1\) for \(b\ge n+2\). Also \(L<2b+1<2(L-1)\) under \(n\ge5,\ b\ge9n\), so the canonical index is one and the budget is negative. The bound \(2c\le nL-n-1\) gives \(2c-r\le n(n-1)\) as required. Finally
\[
 q\le \frac{b+3n-7+3/n}{4}+1\le (b-1)/3
\]
from \(b\ge9n,\ n\ge5\). Consequently every graph and residual rank gate is met. This is a new unbounded opposite-side layer of the whole-source method, not a claim of priority relative to every archive or of unrestricted H3.
