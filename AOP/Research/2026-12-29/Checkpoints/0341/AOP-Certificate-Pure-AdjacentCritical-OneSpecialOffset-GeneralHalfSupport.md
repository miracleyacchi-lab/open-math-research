# Pure adjacent critical ranks with one positive-slack column and general half support

This extends the pure one-missing-cell/shared-A-arm method beyond H_0=C. It uses the genuine weighted-link owner graph and its actual scalar/multiple-kernel repair, with a joint two-cell row argument. In particular the difficult case where the positive-slack owner cell initially has too many packet columns is repaired simultaneously with the new shared point, not inferred from separate local ranks.

## 1. Statement and arithmetic

Let W be an even physical core as in the full-half support theorem, M even, w projective dimension sum, C=w−1≥1. Choose
   C≤H_0≤M/2−1,    0≤J≤M−2(H_0+1),
   h_0=H_0−C,
   k≥max(C+ε,h_0),  ε≥0 integer,
   H=H_0+Jk, q=(J+1)k+H_0, p=Mk−q.
Impose k≤p≤(M−1)k. Let D=gcd(k,q)=gcd(k,H_0). Require D|C and D|ε, and
   gcd(p,q/D) divides ((p+1)C+ε)/D.
For example for any sufficiently large k coprime to H_0 the gcd gate can be achieved by choosing ε from 0,...,gcd(p,q)−1 (≤M−1) with ε≡−C mod gcd(p,q), then ensuring k≥C+M−1. Thus infinitely many k are available under the natural density gate. The case ε=0 is the no-special-slack case below.

There will be p+1 B columns with D_j=C except ONE special column having D_*=C+ε. Put k'=k/D,q'=q/D, Q_{0,j}=−(D_j/D)(k')^{-1} mod q'. Choose Q sufficiently large in a solution class of
   pQ≡Σ_j Q_{0,j} mod q'.
By exactly the integer allocation of AOP-Certificate-Pure-AdjacentCritical-SharedA-Rowwise-ActualMultiCoker-AffineOffsets.md, choose positive L_j with L_j≡Q−Q_{0,j} mod q', sum Q, approximately evenly distributed, set Q_j=Q−L_j and
   m_j=(k Q_j+D_j)/q.
For large Q every m_j grows, so impose all needed private and shared counts nonnegative and d H_0≥k with d=m_j or m_j−1. Define
   a=kQ, b=Σ m_j=(p a+(p+1)C+ε)/q, r_0=pQ.
Then actual r_0 pure affine tangents are independent and r_0+1 fill. Indeed r_0(a+b+C)−Mab=−(C+ε)Q with 0<(C+ε)Q≤a<a+b+C, so these are the true adjacent critical ranks and every secant rank has expected dimension.

For sufficiently large even M, H_0≤M/4−1/2 allows J=M/2−1, giving aspects approaching 1 after transposing A,B as k grows. More generally this gives nonperfect affine rational families for many fractional H_0/k, rather than only the H_0=C offsets. Exact gates rather than any arbitrary aspect coverage are claimed.

## 2. Old grid and simple deficient rows

As before use Q A blocks width k, p+1 B blocks m_j, one missing cell per A row, L_j missing rows in column j. Put one actual pure point in every present cell, so inclusive B radial count p per row, inclusive A count Q_j per column. A present cell has lower slack ε_j=D_j−C (zero except special col), and a missing cell slack D_j. All zero-slack present cells are actual full by the genuine one-owner outside-coordinate theorem AOP-Certificate-OneOwner-OutsideCoordinate-GenuineMixedAllSignsExtension.md with selected H_0,J. Its perfect repair gate is k≥h_0, provided here. Such local physical rank conditions are nonempty opens as in the previous pure theorem.

Rows with special cell missing (or ε=0 in any row) have only one deficient cell. Its p actual B radials and Q_j A fibers give exact lower slack C+ε (or C when ε=0) by the accepted projected packet full natural even density. Adding one actual shared A fiber fills it since k≥C+ε. This gives the same genuine local row augmentation open as in the one-missing-cell source.

It remains to construct the rowwise JOINT rank when ε>0 and special cell is present. The row then has two deficient cells: the present special owner cell with intended lower slack ε, and its unique missing normal cell with slack C. All other present cells are perfect (to be supplied later by their nonempty rank opens).

## 3. Common actual radial graph, outside reduction

Fix such a row. Use the genuine H_0 full-half support graph of AOP-Certificate-General-H-FullHalfSupport-InterpolatingDigitWeights.md and weighted-link free polynomial construction of AOP-Certificate-General-H-WeightedLinks-FreeOwnerPolynomial-AllSigns.md. Remove J outside coordinate words' k radial kills as in the outside extension. The resulting p=(M−1)k−(H_0+Jk) actual independent W×A labels are the row's p points. Designate exactly the special present cell's actual own point as the graph eigenmark with τ=1, δ>1. Its A polynomial A_g of degree<k is freely selectable with all coefficients nonzero by true weighted link slopes. It can and will be chosen coprime to Pτ=1+x+...+x^{H_0}. After quotienting the filled outside words, the active polynomial space is Q_poly=C[x]_{<k+H_0}. Its true owner residual tangent is T0=Pτ C[x]_{<k}+A_g V_W, rank k+C, with h_0-dimensional coker; V_W mod Pτ has rank C. All other row point radial labels are exactly the remaining actual graph/link/outside marks, assigned freely to their cells.

In BOTH deficient cells fill J m outside spaces by genuine external A fibers, one per removed W coordinate and per B basis, exactly as in the outside mixed extension. Thus all graph tails disappear, and active quotients are the same polynomial space. In the special present cell let b0 be the true owner's B label and B' dimension d=m−1. Its remaining external A count α' satisfies
   α' k=(k+H_0)(m−1)+h_0−ε.
In the missing normal cell no owner, d=m and α' k=(k+H_0)m−C.
Both counts follow by subtracting J m k from the literal directional count. All allocation is possible for large m.

Choose d private labels in each such packet with actual endpoint binomial E_{H_0}−z_i E_0 at respective B' coordinate b_i (or the B coordinates for missing cell), z_i the d-th roots of unity. Their normalized rank d k is independent. In the private quotient ⊕ C[x]/(x^{H_0}−z_i) use the circular Fourier basis of d H_0 positions. A genuine shared start p uses W coordinate E_{p mod H_0}, B vector Σ_i z_i^{floor(p/H_0)} b_i, and its k A columns map exactly to positions p+a mod(dH_0), 0≤a<k (normalize by the fixed nonzero A weight scales). Every physical W endpoint binomial and shared monomial label is genuine by the selected graph construction.

## 4. Case ε≥h_0: both packets lower (possibly exact)

If h_0>0 select c∈[0,H_0−1] with x^c outside V_W mod Pτ. The exact root-vanishing free-A_g lemma of the weighted-link source, using k≥h_0, gives one actual choice of A_g so that the h_0 consecutive monomials x^{c+r}, 0≤r<h_0, are independent owner-coker classes. If h_0=0 simply take c=0 and any coprime A_g. This choice is realized by the same genuine weighted row graph.

The special present B' packet, after its private rank, has s k=dH_0−(ε−h_0). Choose s consecutive shared starts to fill exactly the complement of the circular interval at positions c+h_0,...,c+ε−1 (an empty interval if ε=h_0). The missing cell packet has s k=dH_0−C. Choose its old shared starts to fill exactly the complement of circular positions c+ε,...,c+ε+C−1. This is possible by starting immediately after the omitted interval in each circle. Thus their old projected ranks are independent. The special cell has precisely owner coker h_0 and packet coker ε−h_0; the missing cell has C. Those dimensions total Δ.

Use the SAME new W label E_c in both cells. In the special present B component choose b0+Σ_i b_i (the Fourier start c). In the missing B component choose Σ_i b_i, also start c. The new common A polynomial column x^a therefore contributes owner-slot x^{c+a} and maps in both packets to position c+a. Because k≤dH_0, distinct a in [0,k−1] are distinct circular positions in each packet. Use A column groups a=0,...,h_0−1 (only owner coker), a=h_0,...,ε−1 (special packet coker as coordinate basis), and a=ε,...,ε+C−1 (missing packet coker as coordinate basis). All these are present by k≥C+ε. The first group is independent owner coker by construction. The two later groups may have owner-coker components, but the packet target rows are disjoint and mapped exactly by their assigned groups. Hence the induced combined map to the two cells' direct sum of cokers has full rank Δ, by elementary triangular rank. The same A velocity and same W label were used, not separately arbitrary projections.

## 5. Case 0<ε<h_0: actual old relative repair and joint new augmentation

Set t_0=h_0−ε>0. There exists c∈[0,H_0−1−ε] with x^c outside V_W mod Pτ, since these H_0−ε=C+t_0 monomials are independent in C[x]/Pτ and their span exceeds dim V=C. Choose actual A_g by the root-vanishing weighted-link lemma so that ALL h_0 consecutive monomials x^{c+r}, 0≤r<h_0, are independent owner-coker classes. The k≥h_0 gate suffices. Set c_old=c+ε≤H_0−1.

The special present B' packet has s k=dH_0+t_0. Choose consecutive circular shared starts beginning at c_old. Its columns cover the circle and repeat exactly the first t_0 positions (here t_0<k≤dH_0). These first t_0 columns lie in the first shared fiber and their repeated copies in distinct later fibers from the first. Their differences restore unique private compensations and give true independent kernel relations, in fact a basis of the t_0-dimensional packet kernel. Initially special cell has full B' packet, owner coker h_0, and this t_0 kernel. Move its FIRST shared actual B label by addition η b0, leaving all other labels fixed. The induced derivative of these relations in the owner slot is the LAST t_0 monomials of the chosen consecutive coker basis,
   x^{c_old+r}=x^{c+ε+r}, 0≤r<t_0.
Thus the true kernel is exhausted at some η≠0 and the special cell reaches its exact independent lower rank with remaining coker ε, by the actual rank-block minor argument. No arbitrary relative kernel map was assumed.

The missing normal cell packet has s k=dH_0−C; choose consecutive starts to omit exactly the circular positions c+ε,...,c+ε+C−1. It is already independent with coker C and unaffected by the special col motion.

Now use new shared W label E_c, B component b0 in the special cell (no B' component needed), and B component Σ_i b_i (Fourier start c) in missing cell. At η=0 the new A columns a=0,...,ε−1 give the FIRST ε monomials of the chosen owner-coker basis and no missing-row contribution. The new A columns a=ε,...,ε+C−1 give coordinate basis in missing coker, possibly with extra special owner components. These Δ columns are independent mod the old initial span by triangular rank. The t_0 old special kernel derivatives are independent also modulo those new columns: they have zero missing-coker components, so any intersection with the new images must involve only the first ε owner classes, which are independent from the LAST t_0. Therefore the same η variation has a nonzero induced t_0 minor for the AUGMENTED combined rank as well. The expanded rank-block minor gives full combined row span with these Δ new A columns for some η≠0. The old lower rank and augmented full rank are nonempty open conditions in that same η parameter, so can both be satisfied at once. This proves the genuine lower and joint augmentation together. The moving shared B label belongs to an external A point in the special B column of another row, so its actual motion stays in that column and changes no missing-cell label in this row.

## 6. Global intersection and true rank

For each row, the constructed joint witness for its deficient cells uses one common actual set of row radial labels, its designated present owner when applicable, independently selectable external A labels from disjoint other-column points, and one shared new W label with its B-block components. These are precisely free restrictions of the global point parameter space. Thus the old lower ranks of deficient cells and their combined full rank after adding that row's new A-arm are nonempty Zariski opens when pulled back to the global product. Include all perfect-cell rank opens, also nonempty by their exact mixed theorem. Global pure parameter product is irreducible; hence the finite intersection is nonempty. In particular we do not separately choose new W labels for different rows in the resulting simultaneous configuration.

The old tangent sum decomposes into the coordinate cells as in the earlier pure theorem. It has total deficit ΔQ and true independent expected rank. The single extra actual point's A velocity splits independently over A rows; each row's verified joint map fills exactly its own deficiencies after factoring out all perfect-cell components. Therefore one shared actual A-arm fills the entire old global coker. The exact critical arithmetic in §1 proves true adjacent ranks and all-rank expected dimension.

No arbitrary multiple positive-slack columns for H_0>C, arbitrary H residue, odd cores, or all AOP is inferred. This is a new genuine nonperfect family. The earlier H_0=C theorem remains stronger for arbitrary positive-slack distributions, and ε=0 is the broad one-missing-cell case. No Lean or novelty-priority claim.
