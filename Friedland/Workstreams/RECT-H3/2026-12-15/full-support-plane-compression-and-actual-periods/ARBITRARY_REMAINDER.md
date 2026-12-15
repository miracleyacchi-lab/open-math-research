# Arbitrary remainder periods from overlapping normal groups and Plücker stabilization

**M.** In strict rectangular H3 put \(N=ab,\ L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=N-r,\ d=E-L,\ h=r-c\). Write \(E=md+s\), and for \(0<s<d\) set \(g=\gcd(d,s),\ v=d/g,\ q=s/g\). Assume
\[
 \begin{gathered}
 2\le d\le b-2,\qquad a\ge s+4,\qquad m-1+v+q\le b,\\
 r-q\ge vm+\binom{vs}{s}-1 .                                  \tag{A}
 \end{gathered}
\]
Then the actual \(r\)-point tangent span is full and an integer witness follows by the known bridge. The last inequality is effective though deliberately conservative. In particular for fixed \(a,d\) admitting \(a\ge s+4\), it holds for all sufficiently large \(b\) in the relevant remainder classes. The remainder \(s=0\) has the earlier one-row proof without (A).

## Actual input and aim for a block of arbitrary length

Use Sections 2–3 of the pinned December 4 `full-normal-sums-gale-period/PROOF.md`, exactly as in the remainder-one extension: for at most \(b\) distinguished marks the \(d\)-dimensional normals are independently adjustable graphs over the base of dimension \(b+d+2\), with \(a-4\) graph coordinates, and base normal sums have rank \(\min(td,b+d+2)\) for \(t\) normals. We establish an injective block on \(\ell\) Gale rows for **every** \(1\le\ell\le v\), with exactly
\[
                   \ell m+q_\ell,\qquad q_\ell=\lfloor\ell s/d\rfloor
\]
labels. For \(q_\ell=0\) use disjoint \(m\)-sets in their own rows by the full normal sums. Below fix \(q_\ell>0\), a list of \(q_\ell\) distinct pivot labels, and let \(z=\ell s-q_\ell d\ge0\). Form the input space
\[
                    \mathcal B=\bigoplus_{p=1}^{q_\ell} K_p\ \oplus\ \mathbb C^z ,
 \qquad \dim\mathcal B=\ell s .
\]
The last variables are dummy columns used only to witness a square rank test; they are removed before creating the Gale matrix and impose no assumption on the tensor. For each row \(i\) fix the map \(A_i:\mathcal B\to W\) sending \((x_p,u)\) to
\[
           A_i(x_p,u)=\sum_p\lambda_{ip}x_p + \sum_j u_j \eta_{ij},
\]
where the \(\lambda_{ip}\) are scalar parameters and each dummy index \(j\) is assigned to one predetermined row; \(\eta_{ij}\in W\) can vary freely for the assigned row and is zero for all other rows.

For a potential row group \(I\) of \(m\) labels avoiding all pivots, let \(S_I=\sum_{k\in I} K_k\), \(\dim S_I=md\). Write \(Q_I:W\to W/S_I\) for the quotient. The line in \(\bigwedge^s\mathcal B^*\) associated to this group and row is the image of the top exterior power under \((Q_I A_i)^*\), interpreted as the zero subspace if its rank is less than \(s\). The wedge product of the \(\ell\) row lines is nonzero exactly when the stacked square map \((Q_{I_i} A_i)_i\) is an isomorphism.

## Overlap witness

Use one set \(C\) of \(m-1\) common nonpivot labels and \(\ell\) exclusive distinct labels \(j_i\), giving \(I_i=C\cup\{j_i\}\). With the \(q_\ell\) pivots, their total number is \(m-1+\ell+q_\ell\le b\). Reserve \(s\) graph coordinates. Use the remaining \(a-4-s\) to arrange that each \(I_i\) and each \(C\cup\{p\}\) projects to a basis by normal direct sum in
\[
 W'= W_0\oplus\mathbb C^{a-4-s},\qquad
       \dim W'=E-s=md .
\]
For each specified set the base normal sum spans \(W_0\) since \(md\ge\dim W_0\); the free graphs can realize any map on its direct-sum domain and hence an isomorphism on the remaining base-sum kernel. The conditions are nonempty opens and hold simultaneously. The projected normals of the common labels span a codimension-\(d\) space \(W_C\). Projection to \(W'/W_C\) identifies each pivot and each exclusive projected \(d\)-plane with one common \(\mathbb C^d\).

Set the graphs to the \(s\) reserved coordinates zero on the common labels and all pivots. Then independently choose them on each exclusive label to realize any map \(V_i:W'/W_C\to\mathbb C^s\). Modulo the row group's normal sum, the pivot part of row \(i\) is, up to row sign,
\[
                V_i\Big(\sum_p \lambda_{ip} x_p\Big)
\]
in these common quotient coordinates. Choose \(q_\ell d\) of the available \(\ell s\) row-coordinate slots by allocating each of the \(d\) coordinate indices to \(q_\ell\) distinct rows, with at most \(s\) distinct indices per row. For example list the \(q_\ell d\) successive indices cyclically \(1,\ldots,d,1,\ldots\), and cut the list into consecutive blocks of length \(s\) and a possible shorter block; \(s<d\) avoids repeats within each block. The maps \(V_i\) use these coordinate projections in their assigned slots. Choose \((\lambda_{ip})\) so every required \(q_\ell\times q_\ell\) submatrix of its rows is invertible, possible by distinct-node Vandermonde. Thus the pivot parts give an isomorphism onto the used slots, independently for each coordinate index. The unused \(z\) slots are supplied by the dummy columns assigned to their rows, taking \(\eta_{ij}\) in the reserved graph coordinate space along these slots. This is a square isomorphism, proving the overlapping wedge nonzero at generic actual pair, scalar and dummy data.

## Move to disjoint row groups

Fix a row \(i\), the pivots, and the \(\lambda,\eta\) parameters. At the generic point, let \(F_i(k)\) be the span rank of the row lines over all \(m\)-sets in a specified eligible \(k\)-set (eligible means nonpivot). Permutations of nonpivot labels do not change the meaning of the scalar or dummy choices: the latter form a vector bundle in \(W\) over the pair configurations. Thus \(F_i(k)\) depends only on \(k\), on the common generic open of these finitely many ranks. Its value at \(k=m\) is at least one by the overlap witness and symmetry. If \(F_i(k)=F_i(k+1)\), spans for two \(k\)-sets related by one swap coincide, as both lie in the span for their union and have the same dimension. Connectivity under swaps then gives the full eligible span already at \(k\). Hence the full eligible span is attained by
\[
                    k=m+\binom{\ell s}{s}-1,
\]
the bound using the ambient dimension of \(\bigwedge^s\mathcal B^*\). If fewer eligible labels existed, one could still use the full span; here (A) guarantees enough even after earlier choices.

Starting with the nonzero overlapping wedge product, replace its row line one row at a time by a row line from an \(m\)-set disjoint from all previous replacements and all pivots. At each step the line to be replaced is in the linear span of such eligible choices: their pool has at least \(r-q_\ell-(\ell-1)m\ge m+\binom{\ell s}{s}-1\) labels by (A) and \(\ell\le v\). Since the wedge is linear in this one factor and currently nonzero, some eligible choice preserves it. All groups are disjoint at the final step. Symmetry gives the corresponding rank test for any prescribed grouping of the \(\ell m+q_\ell\) labels. This argument does not identify or duplicate radial labels and does not extend the explicit normal model beyond \(b\) distinguished pairs.

Discard the dummy columns. The genuine pivot map into the row quotients is injective as a restriction of the square test. In the Gale matrix put each row's \(m\) labels exclusively on that row with coefficient one, and use coefficients \(\lambda_{ip}\) on the pivot labels. A kernel relation first forces all pivot values zero by the quotient injection, then all row-local values zero by the full normal sums. Thus the actual \(\ell\)-row block is injective.

## Critical assembly and size comparisons

Divide \(h\) rows into full \(v\)-row blocks and one block of \(\ell=h\bmod v\) rows if needed. The proved capacities add to \(\lfloor hE/d\rfloor\) exactly. By the critical budget \(rd\le hE\) this suffices for \(r\) labels. Underfill via restrictions just as in the remainder-one theorem, intersect the finitely many actual rank-open conditions, and take the Gale array of full row rank by generic perturbation. Tangent annihilation and the integer-grid bridge are unchanged. In checking underfilled blocks, enough auxiliary labels exist because (A) in particular implies \(r\ge vm+q\).

For instance fix any \(d\ge5\), take \(a=d+3\), and let \(b\) grow in a congruence class giving \(E\bmod d=2\). The critical normal dimension is \(d\) at
\[
       c=(a-1)b-(a-2)-ad
\]
for every sufficiently large such \(b\): the upper endpoint \(NL/E-L\) equals this \(c\) plus \(ad(a+d-2)/(b+a+d-2)\), and the lower endpoint \(NL/(E+1)-L\) equals \(c-a+a(d+1)(a+d-1)/(b+a+d-1)\). These are strict H3 shapes for large \(b\), with canonical negative first-layer budget. All inequalities (A) eventually hold: \(m\sim b/d\), \(vm\sim b/g\), \(r\sim(a-1)b\), and all other quantities in (A) are fixed. For these remainders \(2\ne d-\gcd(d,2)\); the December 4 graph penalty there was \(d+2\), larger than the \(a-4=d-1\) available. This compares only the fixed named proof gates. The dimension of a possible defective branch outside these new gates remains unresolved, and neither Lean nor official acceptance is asserted.
