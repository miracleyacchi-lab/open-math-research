# Reverse incidence with multiplicity Y in the first negative regime

**M.** In strict rectangular H3 assume \(E=2L+Y\), \(Y\ge2\), define \(K=r-2c>0,\ P=c-K\), and \(k_*=\lceil P/K\rceil\). A sufficient full actual tangent-rank theorem is
\[
 \begin{gathered}
 a\ge Y+4,\quad b\ge8,\quad L\ge\max(14,2Y+8),\\
 P\ge2K,\quad c\le K\lfloor L/Y\rfloor,\quad
 (a-3)(b-3)\ge 2k_*+3,\quad (a-2)(b-5)\ge2k_* .
 \end{gathered}                                             \tag{I}
\]
This gives actual full rank and the established bounded integer-grid witness for every format under these exact gates. It applies with unbounded \(Y\). The ceiling gate is genuine here: \(P/K\le L/Y-1\) by itself does not give it when \(Y\nmid L\). No claim for the overflow is made.

Use the internal-bin reverse incidence proof of the first negative layer as dependency. Balance the \(P\) pair groups among \(K\) triple sources. Every bin size \(k\) is at least two by \(P\ge2K\). Send every pair's two genuine ordinary cross rows to its successor on the internal cycle. In one bin there are \(f=2k+3\) fixed marks, and
\[
              kY\le L-Y .
\tag{2}
\]
The starting radial subspace, literal derivative and triple lift are unchanged. Each triple initial conormal vanishes generically because \(r-3\ge(a-3)(b-3)\): indeed \(r-3=ab-2L-Y-3\), and the difference is \(L-Y-2\ge0\).

## Weighted geometric section

For each target \(j\), use the same linear system \(S_j\) of forms killing the two own tangents, all \(f\) fixed products and two predecessor crosses. Its dimension is \(r+Y-f\) by the same independent cells. Choose \(Y\) independent generic sections in each of the \(k\) systems, and call their respective spans \(D_j\). We construct a generic integral common zero section in the Segre with exactly these \(kY\) defining linear sections.

The internal-bin proof's one-sided projection freedoms and exact base classification are independent of \(Y\), so apply under (I). For weighted forced strata we can sharpen the component count when \(a\ge6\): **any intersection of at least three distinct base systems is finite**. Here is the precise verification. In the second factor \(b\ge8\) all intersections of the labelled supports of size at most four have exact common-label spans. In the first factor with \(a\ge6\), any nonempty product intersection positive-dimensional there has the same label-span description in that factor. For \(a\ge8\) this is immediate. For \(a=6,7\), a possible overlong support union only matters for disjoint grids of size \(4+4\) or a disjoint grid and atom of size \(4+3\): as these components have the same symmetric supports in the second factor, their product intersection is empty. More formally, after the first two finite supports, if a positive-dimensional first cap occurs it has an exact common-label support of size at most four. Its only way to have size four is still the predecessor grid of some component, all finite caps so far being that same grid. A subsequent disjoint grid would force the second intersection empty. Any other oversized union (size seven with first dimension six) yields at most a vector line, not positive dimension. An overlapping union can exceed six only for two size-four grids with intersection size one, impossible because grid labels are unions of whole disjoint owner pairs. This proves the assertion about positive-dimensional first caps inductively. In the case of positive dimension in the second factor, the first caps needed below always include an owner two-span, so their intersections with other labelled supports are exact even at \(a=6\).

Now if one factor in three base systems has at least two common labels, at most two systems can include both in a finite component, by the internal predecessor cycle and the fact that an atom adds just one external label. Thus there must be a full axis there, imposing the third system's owner pair in the opposite factor. Among the two finite components, two grids can share two labels only from one of their own groups (or, for a two-cycle, there are not three systems). A grid and an atom with a two-label overlap have the atom's owner as the grid's predecessor, so the grid contains only those two systems' owner groups. Two atoms with a two-label overlap must swap one label from each owner group. In all these cases the simultaneous opposite finite caps lie in the first two systems' owner labels and cannot meet the third's disjoint owner pair. The only other possibility is a finite owner-axis cap in this factor, with opposite axis full. For its two own labels to lie in the other finite cap, that other cap must be the successor grid and has the same opposite disjointness. Thus the full product is empty if any factor was positive-dimensional.

For \(|I|=1\) forced systems, base dimension is at most \(b\); for \(|I|=2\), at most six; for \(|I|\ge3\), it is finite. Every other section imposes one scalar condition pointwise, independently across all \(kY\) section parameters. The generic cut therefore has respective forced dimensions at most
\[
     b-Y(k-1),\quad 6-Y(k-2),\quad 0.
\]
They are at least two below the expected \(L-kY\) by \(a\ge Y+4,\ L\ge2Y+8\) and (2). Negative bounds mean no such points. Generic smoothness on the nonbase universal incidence, the dimension theorem, and regular sequence/Cohen–Macaulay/Serre then give a reduced normal complete intersection exactly as in the first-layer proof. Koszul/Künneth gives connectedness and identifies the full span of vanishing \((1,1)\) sections with \(D=\sum_j D_j\). Thus the zero section is integral and spans \(D^\perp\) in the ambient matrix space. Here no curve Bertini is needed, since \(Y\ge2\) and (2).

Stationary-pivot independence of the \(kY\) displayed forms follows by Hall–Rado: each system's restriction has dimension \(L-4\), and any two eligible systems sum to \(L\); repeated multiplicity \(Y\le L-4\) and total \(\le L-Y\) suffice. For a receiving pivot, there is just the special successor with dimension \(L-6\), all others have \(L-4\), exactly as in the internal proof. A subset supported on at most two distinct systems has multiplicity \(\le2Y\), and its own span is sufficient (or a single special span \(L-6\ge Y\)). Any three includes two ordinary restrictions summing to \(L\). Hence all the other \((k-1)Y\) section restrictions there are independent. This proves
\[
                   \dim D=kY,\qquad D\cap T_j^\perp=D_j .
\]

## Exact extension and global rank

Use \(r-f\) general common free radial points on the integral section. The independent evaluations on \(S_j/D_j\), of exact dimension \(r-f\), cut its kernel to the desired \(D_j\). For the triple extension \(G\), there are now \(kY\) candidate scalar combinations. Split the target groups between the first two moving pivots, as in the first-layer proof.

* For \(Y\ge3\), take at least one target at each moving pivot, possible since \(k\ge2\). This gives at least three coefficient variables per moving side. For \(Y=2\) and \(k\ge4\), take at least two target groups per side, again enough. The six compatibility rows are generic rank six: prescribe six off-diagonal evaluations independently for each basis form using the exact one-sided projection freedom; choose the disjoint witnesses two for each stationary edge and one per moving side for the last two rows. All nonempty opens coexist.
* For \(Y=2\), \(k=2,3\), discard all compatibility rank; \(kY\le6\le L-Y-6\) by \(L\ge14\).

Thus the extension-space dimension before the fixed exterior radials is at most \(r-3\): in the first case use
\(ab-(3L-3)+kY-6\le ab-2L-Y-3=r-3\);
in the second use the corresponding bound without subtracting six. Per-side prescribed restrictions are independent, so extension zero forces all scalar variables zero. The \(f-3\) fixed exterior radial tests are independent on the homogeneous triple annihilator as before; the remaining extension-space dimension is at most \(r-f\), and its intersection with \(D\) is zero by the stationary pivot. The same general free radial points on the common integral section therefore kill the entire extension space, jointly with the \(S_j\) cuts. This is an exact injective test in that bin, with a nonempty rank-open in the unrestricted actual marked configuration. Intersect the rank opens for all bins and the initial generic radial/triple conditions. The true derivative is surjective onto its cokernel by the original exact factorization of the tangent map, hence the actual critical tangent map has full rank. Apply the established integer-grid bridge.

## Numerical interpretation of the ceiling gate

Criticality gives \(KL-cY=\sigma\ge0\). If \(Y\mid L\), the ceiling gate is automatic. More generally it is precisely \(\sigma\ge K(L\bmod Y)\). For \(Y=2\), odd \(L\), failure can be written explicitly with \(n=a-2\), \(j=n-K\):
\[
 j\ge1,\qquad j\equiv n\bmod2,\qquad
 n^2+2n+2 < jL \le (n+1)(n+2)-j .
\]
Indeed \(r=n(L-n-2)-2\), \(r\) is even for odd \(L\), and failure is exactly \(KL<r\le K(L+1)\); this yields the displayed interval. In particular \(b>(n+1)^2\) makes \(K\ge n\), so the odd ceiling gate holds. This follows from \(K\ge\lceil 2r/(2L+2)\rceil=\lceil n-(n+1)(n+2)/(b+n+1)\rceil\). No proof for the actual coupled residue exchange in the displayed bad bands is supplied here.

For unbounded \(Y\), there are many explicit nonvacuous allowed-format rays. For example, fixed \(a\ge Y+4\), fixed \(Y\ge2\), and sufficiently large \(b\) ensure the geometry and numerical gates for every eligible \(c\): \(K\ge\lceil nY/2\rceil\) from the strict critical upper bound once the difference \(nY/2-rY/(2L+Y)\) is less than \(1/2\) (zero is not needed). Then \(c/K\) is less than \(\lfloor L/Y\rfloor\) using \(r=nYu+n(v-n-2)-Y\), \(L=Yu+v\), \(0\le v<Y\le n-2\). Also \(c/r\to1/2\) for all critical \(c\), so \(P>2K\) eventually; \(k_*\le L/Y-1\) when the ceiling gate holds, giving both numerical area inequalities for sufficiently large width. This is not unrestricted H3.
