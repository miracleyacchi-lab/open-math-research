# A second-order obstruction from projected old products, at every Gale rank

Strict rectangular H3; notation and inputs are from uniform-high-rank-contact/{PROOF,LIFTS}.md and non-equality-routing-and-bounded-obstructions/{CONTACT_REFINEMENTS,DUAL_SUBMERSION}.md at c703cfc34e3274b24fd9f8cbdc486789e953cd23. Assume a generic defect, with either noncontained or contained right span. Write
\[
 A=a-1,\ B=b-1,\ L=A+B,\ R=r-1,\ d=AB-R=E-L,\quad u=A-k,\ v=B-k,
 \qquad K_0=\min\{q\ge1:q(L-q)>R\}.
\]
Here \(A,B\) denote dimensions. Set \(U=\dim\sum J_i\) and \(D_*=U\), except that \(D_*=E-p\) when \(p=c,\ s=1\).

**Test.** For every \(1\le t\le u\) there must be an integer \(0\le l\le R\), with \(h_t=d-t(L-t)+l\ge1\), satisfying
\[
 D_*-m-j\ge t(L-t-k)-l,\qquad
 l\min(K_0,h_t)\le 2kt.                                      \tag{1}
\]
Moreover, for each integer \(1\le e\le l\),
\[
 e h_t\le2kt\qquad\text{if}\qquad
 e=1\quad\text{or}\quad 2K_0(R-e+1)>eAB+(e-1)R .             \tag{2}
\]
In particular \(d-t(L-t)+1>2kt\) forces \(l=0\). At \(t=u\) with this gate the lower bound is \(uB\) rather than the first-order \(uv\). The restriction on \(t\) is empty at \(k=A\); this test does not rule out the full-row-rank case.

## Saturating the right span

Use \(H=P\) if \(p<c\) or \(s=1\). Otherwise put \(H=(\sum J_i)^\perp\) inside \(W\). Then \(\dim H=E-D_*\), and \(H\) and \(P\) induce the same image in the dual pair tangent at every label: for \(p<c\) this uses \(U=E-p\), and for the enlargement it uses \(\sum B_i=\sum J_i\) from CONTACT_REFINEMENTS.md. Thus \(H_i=H\cap K_i\) has dimension \(E-D_*-w\), i.e. codimension \(D_*-m-j\) in \(K_i\).

Every matrix in \(H_i\) has rank \(\le k\). For \(H=P\) this follows by varying the single mark \(z_i\) with \(Tz_i\) in \(P_i\), holding \(T\) and all pairs fixed, and using the open of constant marked rank. For the enlargement \(p=c\), take any \(G\in H_i\). Complete \(F_i\) to a basis of \(P\) by a complement that maps onto the pair-derivative image at \(i\). Replace \(F_i\) by \(F_i+\epsilon G\) to obtain nearby \(c\)-planes \(P'\) in \(H\). All pair-derivative ranks stay \(w\) near zero by the preceding image equality and openness. Choose \(T':C\to P'\) by this basis change, taking \(z_i\) to \(F_i+\epsilon G\). Every other \(F_j\) extends locally into \(P'\cap K_j\) by constant rank, giving corresponding \(z'_j\) near the original ones. These are actual incidence points: every slice vanishes at all radial pairs since \(H\subset W\), and marked slices kill both own factors. The marked rank remains \(k\) on the generic incidence open near the initial point. Taking highest coefficients of the minors gives \(\operatorname{rank}G\le k\).

## Paired kernel directions

At \(i\), pass to the own-pair quotients of sizes \(A,B\); the remaining \(R\) pairs are general there. The space \(K_i\) is the annihilator of their \(R\) independent products, so every nonzero member has rank \(\ge K_0\) by the ordinary rank-stratum incidence count in DUAL_SUBMERSION.md.

Choose general \(t\)-planes \(X,Y\) inside the left and right kernels of \(F_i\). In coordinates where its nonsingular block is the identity of size \(k\), each \(G\in H_i\) has zero complementary block, and its two off-diagonal blocks \(D,C\) satisfy \(DC=0\), by the first two coefficients of the Schur complement of \(F_i+\epsilon G\). Restrict the rows of \(D\) to \(X\) and the columns of \(C\) to \(Y\), matching their bases. The trace of the resulting product is zero. The trace pairing gives a nondegenerate split quadratic form on the two \(kt\)-entry matrices, so the dimension of the image of \(H_i\) in them is at most \(kt\), by polarization and orthogonal dimension.

The kernel consists of forms killing both \(X,Y\) separately. Let \(R-l\) be the rank of the old products projected away from \(X,Y\) into the quotient of size \((A-t)\times(B-t)\). The space of all forms in \(K_i\) killing both planes thus has dimension \(h_t=(A-t)(B-t)-(R-l)\), and contains \(F_i\). Hence \(\dim H_i\le kt+h_t\), proving the first part of (1).

## Paying for the projected dependence

The two planes cost \(t(L-2t)\) parameters. For fixed generic old data the plane incidence has fiber dimension at least \(t(u-t)+t(v-t)\), since one may fix the original witness and vary the two planes generally in the kernels. Thus its net parameter allowance is at most \(2kt\). More explicitly the image family of old pairs and planes has dimension at least the old pair dimension plus that fiber lower bound; no genericity of the projected old pairs is asserted.

Choose \(R-l\) independent projected products and charge those old pairs freely. Their annihilator in the quotient is fixed, say \(V\), of dimension \(h_t\), with minimum nonzero rank at least \(K_0\) by lifting to \(K_i\) at the witness. Each remaining pair costs at least \(\min(K_0,h_t)\) conditions. Indeed at a projected first vector \(x\) stratify by \(q=\dim V^t x\). The second vector costs \(q\) conditions. If \(q<h_t\), choose a nonzero \(G\in V\) with \(G^t x=0\). On the rank-\(q\) stratum the differential requires \(G^t\dot x\in V^t x\), by differentiating a local kernel section. This costs at least \(K_0-q\) additional conditions when positive. Equivalently use the tangent condition for a determinantal locus, so singular strata pose no issue. Old vectors can be taken affine; projecting them to the quotient is a surjective linear map. This proves the second part of (1).

Finally choose a general \(e\)-plane of relations on the projected products, in a Grassmann chart. Its old coefficient columns are full spark: some \(e\) are independent, and the irreducible incidence with each successive generic Grassmann choice is symmetric in the old labels fixing \(i\). In the \(e(A-t)(B-t)\) relation equations the differential varying old pairs and coefficient vectors is surjective under (2): the full ambient auxiliary submersion of DUAL_SUBMERSION.md at \(R\) generic pairs of dimensions \(A,B\) projects onto the quotient. For \(e=1\) use instead variation of the second vectors alone, since the first vectors span and all coefficients are nonzero. Restricting the coefficients from a full row matrix to a Grassmann chart preserves the derivative image, as row changes differentiate to zero at a solution. The extra parameters are \(e(R-e)\), but the fiber gains \(e(l-e)\). Consequently
\[
 e(A-t)(B-t)\le 2kt+e(R-e)-e(l-e),
\]
which is exactly (2). All claims are necessary conditions, not a proof of unrestricted H3.
