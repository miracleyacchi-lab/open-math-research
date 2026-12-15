# Sparse ordinary leading bands, including one receiver per source

**M.** In strict H3 let \(E=nL+Y\) with \(n,Y\ge2\), \(s=n+1\), \(K=r-nc\), \(P=c-K\). Suppose \(K>0,\ P\ge2,\ a\ge2n+2,\ b\ge3n+1,\ L-Y\ge n(n+1)\). Put \(h=\lceil P/K\rceil\). The following exact gates suffice for actual full tangent rank and the prescribed grid:
\[
 2h\le P,\qquad hY\le\min(b-1,L-Y),\qquad Y\le b-n-1,\qquad
 f=2nh+s\le r,\qquad (a-n-1)(b-n-1)>f+n^2+s^2 .
\]
There is no condition \(P\ge2K\) and no separate large-width bound. With \(2\le P\le K\), this works with **one receiver per occupied source**. This is a sufficient theorem, not a claim of unrestricted H3.

## Literal source geometry

Use \(P\) groups of \(n\) marked points and \(K\) groups of \(s\) on the \(c\) third-coordinate slices. Balance the \(P\) recipients over the \(K\) sources with at most \(h\) per bin (empty bins allowed). Make a directed cycle that is external to each bin: the graph joining vertices in distinct bins has minimum degree \(P-h\ge P/2\), so Dirac's theorem applies for \(P\ge3\); use the two-cycle for \(P=2\). Each \(n\)-receiver source sends all its \(n(n-1)\) genuine kernel cross rows to its successor using distinct weights, giving the predecessor \(n\times n\) grid normal test. Every \(s\)-source is initially onto the common radial quotient by \(L-Y\ge n(n+1)\). Use a local bin containing \(k\le h\) receivers, their \(k\) distinct external \(n\)-predecessors and one \(s\)-source, with \(f_k=2nk+s\le f\) fixed marks. Empty bins need no witness.

After deleting a receiver's owner axes the predecessor block is full \(n\times n\), and the other \(f_k-2n\) radials are generic products. Fix the whole \(s\times s\) compatibility grid when needed. Its second support is independent of the predecessor second support after the owner quotient because \(b-n\ge n+s\). After a test source pivot its remaining diagonal centers and predecessor support need only \(b-n-1\ge 2n\). First blocks are individually injective after the relevant projection (the deliberate own pivot loss is accounted for); independence of the structured product entries follows from separate second supports, not from jointly independent first blocks. Independent generic scattered products then fit by the displayed area bound, since rank-one products span every linear quotient. At a fixed scattered receiving pivot its own now-zero radial is omitted after projection, since the tested jet already has radial zero. This gives the ordinary receiving, moving and stationary restriction images of dimension \(L-2n\). Two such ordinary families sum to \(L\) because two \(n\)-owner stacks and the pivot fit in both axes; a singleton also fits \(Y\le L-n(n+1)\le L-2n\). Thus Hall tests are valid even for only one target.

## Exact moving span and the genuine extension

The exact rank-one base in the owner quotient is the full predecessor block and the individual scattered atoms, as in the projected-width proof. A single atom's rank-one direction is fixed by its transverse parts; smaller mixed supports are ruled out by independent first vectors and second projection, and larger generic supports by the rank-one incidence codimension \((a-n-1)(b-n-1)>f+n^2+s^2\). All first cap lifts have vector dimension at most \(2n\), hence projective codimension at least two because \(a\ge2n+2\). On the ordinary first classes, the actual evaluated inverse system of a receiver is the annihilator of its owner \(n\)-plane in the second factor. A relation across two row families costs \(b\) equations against at most \(kY-1\) coefficients; a relation within one family costs \(b-n\) against at most \(Y-1\). Thus even with only one family the rank-drop locus has codimension at least two. Over the full-row-rank first open the product kernel bundle is integral. A bilinear form vanishing there is its unique row combination; coefficients are regular off codimension two on projective space, hence constants. This is exact bilinear span, not a claim about other components of the whole zero scheme.

Choose \(Y\) forms per receiver. At every source use fixed pairwise distinct weights at every target, including stationary weight zero, so every literal off-diagonal compatibility cell can be chosen freely per form, scaled by its nonzero weight difference. With \(t=kY\) forms, the true compatibility rank is \(\min(t,s(s-1))\). The common extension space has dimension at most
\[
        ab-[sL-s(s-2)]+t-\min(t,s(s-1))\le r-s.
\]
For \(t\le s(s-1)\) use \(L-Y\ge s(s-1)\); otherwise use \(t\le L-Y\). On the homogeneous source annihilator the \(f_k-s\) fixed exterior radials cut independently: deleting the \(s\) source axes leaves product area \((a-n-1)(b-n-1)\), ample for those generic images. Stationary restriction makes the extension space disjoint from the selected span, and receiving restriction tests make it meet each true receiver inverse only in that receiver's selected forms. The same \(r-f_k\) generic radial products on the integral exact-span component thus recover the true conormal spaces and kill all remaining common extensions. These nonempty rank opens across bins intersect on unrestricted raw marked factors. The global genuine derivative has full rank and the standard interpolation gives the prescribed grid.

## A doubly unbounded half-offset family

For \(n\ge2\) and every even \(T>n\), take
\[
 (a,b,c)=(2n+2,(2n+1)T,(2n+3)T-2n),\qquad Y=L/2.
\]
Then \(r=(2n+1)c/2,\ K=P=c/2,\ \sigma=0\). Indeed \(rL=c(nL+Y)\) and \(ab=r+nL+Y\). Strict admissibility follows from \(c-b=2(T-n)>0\) and \(c<2b<(a-1)(b-1)\). Since \(b\ge(2n+1)(n+1)\), one has \(b\ge4n+2\), \(Y\le b-n-1\), \(Y\ge n(n+1)\), \(r\ge3n+1\) and \((a-n-1)(b-n-1)\ge2n(n+1)^2>2n^2+5n+2=f+n^2+s^2\). This perfect-budget family proves, in particular, both leading index and offset can grow while \(b\) grows only quadratically (choose \(T=2n\)) and the true projected construction still succeeds. It is not an all-format theorem.
