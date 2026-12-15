# Internal cycles and one-sided projection: first negative layer with eight finite exceptions

**M.** In strict rectangular H3 let \(E=2L+1\), \(K=r-2c\), \(P=c-K\), \(k_*=\lceil P/K\rceil\). The actual critical tangent sum is full whenever
\[
 a\ge5,\quad b\ge8,\quad L\ge13,\quad
 (a-3)(b-3)\ge 2k_*+3,\qquad
 (a-2)(b-5)\ge 2k_* .                                     \tag{I}
\]
This extends the reverse-incidence theorem for the first negative layer, with no adjustment of its genuine derivative or integer-grid bridge. Across all strict dimensions of this layer, the only triples not covered by (I) are the eight listed at the end. The full first-layer statement follows if their literal finite tangent minors are all verified; those finite certificates are separate from this proof.

## 1. Internal-bin routing and counts

As in the reverse-incidence proof (dependency), use \(P\) pair groups and \(K\) triple groups at distinct third basis coordinates, using all \(r=2P+3K\) labels. Criticality gives \(K>0,\ c\le K L\), hence \(P/K\le L-1\). In the stated geometric range \(a\ge5,b\ge8,L\ge13\), also \(r\ge 3L-16\): at fixed \(L\), \(ab\ge5(L-3)\). Thus \(r(L-6)>7L\), and the strict lower critical bound gives \(c>(r-1)L/(2L+2)>3r/7\). It follows that \(P>2K\). Balance \(P\) pair groups among \(K\) triple bins, and inside **each** bin cycle its pair groups, so each target receives the two genuine ordinary crosses of the distinct predecessor pair inside its own bin. Every bin has size \(2\le k\le k_*\), and every source pair sends to exactly its successor. Triple sources have a stationary pivot and two weighted moving pivots broadcasting to their own bin split as in the dependency. No triple is a recipient. The derivative is exactly the actual shared-factor projected derivative of the dependency; triple initial conormals are zero on a nonempty open there.

A fixed bin now has just \(f=2k+3\) prescribed marks: its \(k\) own pairs and its triple source, since predecessor labels require no new marks. Denote its disjoint two-label sets by \(O_j\), and the predecessor set of \(j\) by \(O_{\mathrm{pred}(j)}\). In the proof of a fixed bin, it suffices to use its own two-arm tangencies, those predecessor crosses, and the true triple extension. Nonempty rank opens on the same full actual configuration combine across all bins afterwards.

## 2. Projection freedoms

Use the same linear spaces \(S_j\) as in the reverse proof: their forms vanish at the \(f\) fixed products, on the owner \(j\) arms, and on the two predecessor crosses. After quotienting by its two owner first and second spans, the predecessor pair gives a full \(2\times2\) radial plus cross grid; the \(f-4\) remaining marked points impose independent generic rank-one evaluations modulo this grid. This gives \(\dim S_j=r-f+1\), since owner arms cost \(2L\), the predecessor crosses are two more rows, and only two own radial marks had already been imposed. All generic-label assertions in what follows refer to the same fixed-label space and finite intersections of nonempty opens.

For an ordinary external test pivot not in \(O_j\) or its predecessor, quotient farther by both first and second test directions. The additional generic sampling fits because \((a-3)(b-3)\ge f\) from (I). Hence all restrictions on its two actual projected arms are feasible subject only to the radial zero and the annihilation of the two owner first and second directions. The resulting restriction space has dimension \(L-4\) inside the \(L\)-dimensional radial-vanishing space. Two such spaces at the same pivot from distinct eligible owner pairs sum to the full \(L\), as their marked projected two-spans are disjoint in each factor (five generic vectors independent, \(a\ge5\)). This applies equally at a freely chosen extra test pivot, as needed for gradients.

At a recipient \(i\)'s own test pivot, among \(F_j\) with \(j\ne i\) the only special system is its successor, where that pivot belongs to the predecessor. Its restriction space has dimension exactly \(L-6\): two more independent own-arm evaluations must vanish, namely the two predecessor cross cells involving that pivot and its partner. These are on different arms; the remaining predecessor partner radial is one nonzero generic block in the further test quotient and the other fixed products are independent modulo it by the same dimension bound. Consequently Hall–Rado still gives independent restrictions of all \(k-1\) other forms: a subset of at least three includes two ordinary spaces summing to \(L\); smaller subsets have ample individual dimension. At the three triple source pivots all systems use the ordinary \(L-4\) spaces. As before this gives independence on the stationary pivot, and the indicated independence within each moving summand.

For the six compatibility directions at a source **triple**, the earlier full-three-tangent quotient is unnecessary. After the owner quotient, the triple has three independent first directions and three independent second directions (\(a-2\ge3\)). Quotient now **only the second factor** by its three directions. The entire triple \(3\times3\) grid is in the kernel of this projection and consists of nine independent cells. The predecessor grid still has rank four after projection since its two first and two projected second directions remain independent (\(b-5\ge3\)). The remaining \(f-7\) generic fixed products are independent modulo that grid because \((a-2)(b-5)\ge f-3\). Thus the three test radials can be set to zero while all six off-diagonal cell evaluations are arbitrary, and all other fixed equations are met. This is exactly the rank freedom needed in the six compatibility rows. It does not assert arbitrary entire-arm restrictions at all three pivots simultaneously.

## 3. Exact base-locus classification with the improved gate

In the quotient by the two owner first/second directions, the base forms are the annihilator of the predecessor grid plus \(f-4=2k-1\) generic rank-one atoms. A rank-one-or-zero combination using \(u\ge2\) atoms with nonzero coefficients is generically impossible even allowing a free grid term:

* If \(u\le a-2\), the first vectors of the atoms are independent. Project **only the second factor** by the two predecessor second directions to remove the grid term. The projected second vector matrix has rank \(\min(u,b-4)\ge2\); hence the combination has rank at least two.
* If \(u\ge a-2\), fix generic first vectors of full row rank. For fixed nonzero projective coefficients and a free four-parameter grid term, the affine map of the atom second vectors onto the entire owner-quotient matrix space is surjective. Rank-one-or-zero has codimension \((a-3)(b-3)> (u-1)+4\). The incidence over coefficients and grid parameters is proper in the second-vector space. The finitely many supports coexist, so no such combinations occur for generic fixed labels.

For support one, the transverse block of that atom and its two off-diagonal blocks determine the grid block of a rank-one matrix (by any nonzero pivot in the transverse block); the atom itself already has these entries, so the extra grid coefficient must vanish. For support zero, all rank-one products in the predecessor grid are admitted. When owner-quotient product is zero, either first or second lies in the owner span. This proves the exact base locus as a union of components:
\[
 (\langle O_j\rangle,\text{full}),\quad
 (\text{full},\langle O_j\rangle),\quad
 (\langle O_j\cup O_{\mathrm{pred}(j)}\rangle,\ \text{same labels}),\quad
 (\langle O_j\cup\{z\}\rangle,\ \text{same labels})
\]
for each other fixed atom \(z\). The notation means product of the indicated projective spans in the two factors, not identification of first/second vector spaces.

### Dimensions of their forced intersections

A single base locus has dimension at most \(b\). For any two or more distinct systems, any nonempty component intersection has some finite support (at most four labels) in each factor: otherwise two opposite owner axes have disjoint owner spans. Hence its dimension is at most 6. In the second factor every intersection of these finite labelled spans is exactly its common-label span, since \(b\ge8\) and any union of two supports uses at most eight independent labels. Once two finite supports have been intersected their support only gets smaller.

Any positive-dimensional intersection can involve **at most five distinct base systems**. If the second factor has positive dimension, at least two second-labels are common to every finite second support. At most two systems can have both specified labels in their finite second component: if the labels are in the same owner group, only its own or its successor's grid can have both; if in distinct groups, an own-plus-atom component is only possible in one of their two owner systems, likewise any possible grid. Triple labels belong to no owner pair. Any remaining system must use the full second axis with its own first span, so there is at most one remaining by disjoint owner spans. Thus in this branch at most three systems occur.

Otherwise the second intersection is a nonempty point and has a common fixed label \(z\) (and the same following argument would apply whenever there is such a label). At most two systems include \(z\) as own or predecessor. Outside those, any symmetric finite component containing \(z\) in the second factor must be the atom component \(O_j\cup\{z\}\). Two such first spans intersect exactly at the line of \(z\), because the four distinct owner marks plus \(z\) are independent even at \(a=5\); hence at most one such outside system is possible if the first factor has positive dimension. Each axis type can occur at most once (distinct own spans in the other factor are disjoint). This gives at most \(2+1+2=5\) systems. It does not assume that intersections of first-factor spans of eight labels behave in dimension five.

A fixed force stratum with exactly \(I\) systems in their bases imposes one independent scalar condition for each of the other systems on their independent section coefficients. The generic residual dimensions are therefore at most \(b-k+1\) for \(|I|=1\), \(6-k+|I|\) for \(2\le |I|\le5\), and 0 for \(|I|\ge6\); if any bound is negative the stratum is absent. For \(k\le L-2\) these bounds are all at most \(L-k-2\) whenever nonempty, since \(L\ge13\) and \(a\ge5\). For \(k=L-1\) they are at most zero. This supplies precisely the two forced-stratum bounds needed in the dependency's normal surface/higher-dimensional section and curve argument.

## 4. Complete the dependency's reverse-incidence proof

Away from the bases, the universal incidence is a smooth vector bundle of hyperplane conditions, so the generic complete intersection is smooth there. All components have dimension at least \(L-k\); the strict forced-stratum bounds exclude hidden components on base loci. Hence the generic section is a reduced complete intersection; for \(k\le L-2\) it is normal and connected by the same local Cohen–Macaulay and Koszul/Künneth arguments, hence integral. For \(k=L-1\), the first \(k-1\) sections give an integral surface and the final system has finite base on it. The one-pivot gradient freedoms in §2 and Hall–Rado are unchanged, giving image dimension 2 of the final system by the incidence argument. Apply irreducible Bertini for a mobile system not composite with a pencil (Kleiman §5.3). Thus the generic curve is integral too, and in all cases the same Koszul rank gives exactly \(\langle F_1,\ldots,F_k\rangle\) as its full space of \((1,1)\) vanishing linear sections.

The local inverse specialization, now with \(f=2k+3\), proceeds exactly as in the audited reverse proof: \(r-f\) free generic radial points on the integral section cut each \(S_j\) down to its selected line, using the receiver-pivot independence including its special successor. The triple \(G\) extension has \(k\) scalar candidates; if \(k\ge6\) its six exact compatibility rows have full rank by §2 and the two broadcasts, and if \(k\le5\) discard compatibility in the count. The remaining homogeneous dimension is at most \(r-3\) (the small-k count only requires \(L\ge12\)). The \(f-3\) outside fixed radials are independent already on the triple tangent annihilator, since their test factor quotient has dimension \((a-3)(b-3)\ge f\) and they are generic products. Thus the remaining extension space has dimension at most \(r-f\) and intersects the chosen span of \(F_j\)'s trivially by stationary-pivot independence. The same \(r-f\) generic free radials on the integral common section kill it, by its exact span, simultaneously with the receiver-line tests. Actual bin rank opens intersect in the common unrestricted raw configuration; after imposing the full radial and triple generic opens, the genuine first derivative is onto its cokernel. This proves actual critical tangent rank. Invoke the established exact integer-grid bridge as usual.

## 5. Exhausting arithmetic outside eight triples

At \(a=4\), \(E=2L+1\) would imply \(r=2b-5<2c\), contrary to \(cE\le rL\). For \(a\ge10\), the two numerical gates follow from \(k_*\le L-1\) and
\[
 (a-3)(b-3) - \bigl(2(L-1)+3\bigr) = (a-5)(b-5)-13,\quad
 (a-2)(b-5)-2(L-1) = (a-4)(b-7)-12.
\]
These also give automatic tails \(a=9,b\ge10;\ a=8,b\ge10;\ a=7,b\ge12\). For \(a=6,b\ge10\), \(K\ge2\) follows from \(r/E>1\); as \(r=4b-9\) we have \(P/K=(r-3K)/(2K)\le b-15/4\), so \(k_*\le b-3\). Both gates follow. For \(a=5,b\ge15\), again \(K\ge2\), \(r=3b-7\), and \(P/K\le(3b-13)/4\le b-5\), so both gates follow. All remaining \(a,b\) are bounded as just specified (including \(L<13\) and \(b<8\)); enumerate exact integers \(b<c<(a-1)(b-1)\), \((r-1)L<c(E+1)\) and \(cE\le rL\). The only strict exceptions to (I) are
\[
 (5,10,11),\ (5,12,14),\ (5,14,17),\
 (6,6,7),\ (6,7,9),\ (6,8,11),\ (6,9,13),\ (7,7,11).
\]
The bounded arithmetic is exact by these integer inequalities. Literal actual tangent matrices for these eight formats must be separately certified if claiming the entire first negative layer.
