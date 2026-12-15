# The wide E=2b−1 layer by odd star cells and a shared tall pivot

**M.** In the strict rectangular H3 domain write \(n=a-2,\ L=b+n,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r\). Assume \(n\ge3,\ E=2b-1\), and put
\[
 N=b-1,\quad \mu=2c-r-n^2,\quad D=n^2+\mu .
\]
For \(1\le\mu<n/2,\ N\ge8nD\), the actual critical tangent sum is full. In particular for \(N\ge8n(n^2+n)\) the entire \(E=2b-1\) layer holds except possibly the largest \(c\) when \(n\equiv2\bmod4\). The last statement includes \(\mu=0\) by the existing adjacent layer proof.

The only imported geometric argument is the shared whole-source first jet of [shared-source-two-b-layer/PROOF.md](../shared-source-two-b-layer/PROOF.md), at pinned main 2ec6d5e2a581df811abdd78549645d220c55aa46. We give the actual coupled dual test, including how the plane-independence witnesses coexist.

## A coloring with distinct roots

Take \(N\) short groups of \(n\) labels and one tall group with \(n+1\) labels; this gives \(r=nb+1\). Partition the short groups into cyclic clusters of size at least \(n\). Each short group routes \(n-1\) owners to the next \(n-1\) groups of its cluster, retaining one stationary owner. Each short receiver is therefore associated with a length-\(n\) cyclic window (itself and its predecessors). Color the short labels by \(D\) colors so that every such window has \(n^2\) distinct colors, and every color has multiplicity \(m_t\) satisfying
\[
                 |m_t-nN/D|\le 2.
\]
All multiplicities are to be odd except for one special even multiplicity if \(n\) is even. If \(n\) is odd choose any color as special. This parity is consistent because \(D=2c-r\equiv r\equiv nN+n+1\pmod2\).

Here is an explicit existence proof. Write \(j=N\bmod n\), \(0\le j<n\), \(q=\lceil nj/\mu\rceil\). When \(j>0\), make one exceptional cluster of \(qn+j\) groups; color consecutive labels periodically by \(1,\ldots,D\), truncated after its \(n(qn+j)\) labels. The truncation removes \(P=q\mu-nj\in[0,\mu)\) entries at the end of \(q\) full periods, so the distance between equal colors even around the wrap is at least \(D-P\ge n^2\). Each color occurs \(m_t^0=q\) or \(q-1\) times. If \(j=0\), take no exceptional cluster and all \(m_t^0=0\). There remain \(K=(N-qn-j)/n\) clusters of size \(n\), since \(q\le n^2,\ N\ge8nD\); in particular \(K\ge6D\). Each such cluster omits \(\mu\) colors.

Set \(M=nN/D\). Round each \(M\) down to the required parity, then increase enough distinct rounded values by two to obtain \(\sum_t m_t=nN\). This is possible because the initial gap is even and less than \(2D\). The required number of omissions for each color in the \(K\) clusters is
\[
 o_t=K+m_t^0-m_t=K\mu/D+(m_t^0-q)+P/D+(M-m_t).
\]
Here \(P=0\) if \(j=0\). The error from \(K\mu/D\) is at most three. Thus \(0\le o_t\le K\), as \(K\ge6D\) and \(1\le\mu<D\), and \(\sum o_t=K\mu\). List each color \(o_t\) times consecutively and deal this list cyclically to the \(K\) clusters. Each receives \(\mu\) distinct omissions. Use every other color once on its \(n^2\) labels.

Place **all** \(n+1\) tall labels in the special color. Each color now contains an odd number \(2g_t+1\) of labels. Write
\[
 A_t=N-nm_t,\qquad (2n+1)m_t\ge2N+1 .
\]
The first expression counts windows missing this color: each short occurrence belongs to exactly \(n\) windows, disjoint from the windows containing its other occurrences. The inequality holds since
\[
 (2n+1)m_t-2N-1\ge N(n-2\mu)/D-(4n+3)>0 .
\]
In particular \(A_t\le(m_t-1)/2\le g_t\).

## The genuine coupled first jet

Use generic first and third marks \(x_i,z_i\), and the coordinate middle-axis groups. In the tall group keep \(n\) owners stationary and perturb the remaining pivot \(p\) toward the **sum** of all short coordinates. Every short edge has its own pivot. All perturbations use the same parameter.

As in the cited first-jet proof, a surviving dual element consists of bilinear forms \(F_k:C\to A^*\) on the short receivers (the tall initial conormal is zero), each supported on the 2-plane \(P_k\) annihilating its own \(n\) first marks. Every form vanishes radially on all \(r\) labels. Each short source retains a stationary owner, so the shared first-jet lemma forces \(F_k z_i=0\) for the \(n^2\) labels in its associated window. The tall group must admit one extension \(G:C\to A^*\) supported on the 2-plane \(P_*\) annihilating its stationary first marks. It kills the \(n\) stationary third vectors, vanishes on all radials, and satisfies
\[
                      x_p^t G=\sum_k x_p^t F_k .
\]
We need no other tall-pivot condition. This is a consequence of vanishing on the *entire* original tall relation space, not of treating the split destinations as independent.

To force all these forms to vanish, it suffices to exhibit a specialization where this reduced homogeneous system in the forms is injective. Injectivity is an open rank condition relative to the open of full first-mark ranks giving the 2-planes. It can be intersected with the initial ordinary-rank and source-derivative opens on the irreducible space of actual marks. No genericity of specialized third vectors is required for the other opens.

## An odd-cell evaluation code

In each color, designate one center \(o\) and split the other \(2g_t\) labels into \(g_t\) pairs. In the special color take a stationary tall label as center. Choose the actual third vectors so the evaluation code of \(C^*\) is the direct sum of the cells
\[
                  f_i+f_j+f_o=0\qquad\text{for each pair }(i,j).
\]
This is literal: in a disjoint coordinate summand take independent center and first-of-pair vectors and take the second to be the negative of their sum. The total coordinate count is \(\sum_t(g_t+1)=(r+D)/2=c\).

For any receiver support plane \(P\), the values of its form at a cell lie in \(P\), satisfy the displayed vector equations and the radial conditions \(x_i^t Fz_i=0\). If the cell contains a forced zero, the entire cell vanishes. Indeed a zero at the center gives opposite values at each pair and hence zero by the independent two radial restrictions, unless an endpoint is already forced zero, which suffices as well. A zero at a paired label makes the opposite endpoint minus the center, forcing the center to vanish by its radial and the opposite radial, or directly if both endpoints are zero. Independence here is needed only on distinct labels that are not forced zeros: all own first marks occur at forced zeros, and restrictions of other marks to \(P\) are generically pairwise independent. This applies also to the tall form \(G\), which is therefore zero on the special cell.

When a cell contains no forced zero, its center value is on a single line, and given that value the two independent radial equations at a pair uniquely determine its values. There is exactly one scalar variable per such form and cell, and no coupling across cells before the tall-pivot equation. On each nonspecial cell there are \(A_t+1\le g_t+1\) such variables (including \(G\)); on the special cell only \(A_t\le g_t\), all from the short receivers.

## Why the projected lines are independent

Fix one cell, and write \(l=x_p\) as an evaluation on \(A^*\). For this cell, every active short plane is determined by its **own separate** \(n\) first marks, none of which occurs in the cell. For a nonspecial cell the same is true for the active tall plane, whose defining marks are all stationary. With the cell marks and \(x_p\) fixed, all active planes are therefore independently variable over a dense open of the Grassmannian of 2-planes. This is an assertion for one fixed cell, not simultaneous independence of plane parameters across cells.

Project the single scalar solution on \(P\) by \(l\) at all labels. For a nonspecial cell its possible lines span the entire scalar evaluation code (dimension \(g_t+1\)); for the special cell they span the hyperplane of the code vanishing at \(p\) (dimension \(g_t\)). In the latter case write the pair containing \(p\) with \(p\) first. To verify the spans, use center and first-of-pair coordinates in the scalar code. Generically \(l\) and the center radial are independent on \(P\), so normalize the projected center value to one. For every pair \((i,j)\) not containing \(p\), specialize \(P\) toward a plane on which \(x_i,x_j\) become nonzero proportional restrictions, while their common restriction is independent of the center radial and of \(l\); keep all other pair determinants and the center normalization nonzero. Such a specialization exists: choose \(P\) generally inside \(\ker(x_i-x_j)\subset A^*\). For generic cell marks each of the finitely many listed pairs of functionals on that hyperplane is independent, so the required open in its Grassmannian is nonempty. Vary \(P\) slightly toward the generic open. Inverting the two pair equations
\[
 x_i^t v_i=0,\qquad x_j^t v_i=-x_j^t v_o
\]
shows a pole in \(l(v_i)\) with nonzero numerator: the right side stays nonzero, and \(l\) is nonzero on the limiting kernel of \(x_i\). All other normalized coordinates remain bounded. The limit of the projected line is the corresponding first-of-pair coordinate vector. Together with any line having center coordinate one, these give the stated spans. In the special cell \(l(v_p)=0\) identically and no pole at that pair is needed.

The independent variation of the active planes now allows their projected lines to be chosen successively independent, because their count does not exceed the span dimension. This is a nonempty open for each cell; all finitely many opens intersect on the common irreducible first-mark space. The tall equation thus kills every scalar in every cell, proving the required injectivity.

As in the cited proof, surjectivity of the induced simultaneous derivative from the old kernel to its cokernel yields a nonzero leading determinant and hence full rank at actual points. Coordinatewise interpolation of an ordinary full tangent minor of degree at most \(2abc\) yields the original grid witness.

## Width corollary and remaining case

The critical lower endpoint gives \(2c>nL\), so \(\mu\ge0\). The upper endpoint gives
\[
 \mu\le\frac{nb+(n+1)^2}{2b-1}
      =\frac n2+\frac{2(n+1)^2+n}{2(2b-1)}.
\]
At \(N\ge8n(n^2+n)\) the last term is less than \(1/2\). Thus \(\mu<n/2\) unless \(n\) is even and equality occurs. Since \(\mu\equiv nb+1+n^2\bmod2\), equality requires \(n\equiv2\bmod4\), and in that case it can occur only at the largest critical \(c\). For \(\mu=0\) invoke the pinned adjacent layer. The exceptional top value and general noncontained Gale problem are not decided by this criterion.
