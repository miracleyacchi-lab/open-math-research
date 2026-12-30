# Removing the virtual orientation restriction in the bounded-deficit physical theorem

This is a scope addendum to AOP-Certificate-HHOnlyBoundedResidual-RelaxedPhysicalOrientation-LiteralGates.md and its original bounded-deficit source. Retain ALL actual graph, degree, physical detector, connectedness, width, literal packing-hole and true lower sign gates. We may additionally omit the condition h≤l,m≤k on the normalized virtual rank matrix. This follows by using the actual two-term symmetric vertex-product bracket, not by claiming an unproved all-orientation theorem for a fixed one-term Cauchy specialization.

## 1. All rectangular normalized rank witnesses

For the same connected actual coordinate mark graph and shared nodal curve, the all-occupied curve-only compatibility matrix, after absorbing true row/col/source nonzero factors, is

    T_(u,v),(i,j) = X_ui Y_vj · [
       1/(1−γ/(H_u K_j)) + 1/(1−γ/(H_i K_v)) − 1
    ],

with low row u,low col v,high row i,high col j. All effective X,Y scalar entries can be chosen freely. All nonzero vertex products H_i,H_u,K_j,K_v may be prescribed subject only to the single total row-product=col-product equality, by the connected full graph product map. The following witnesses prove max virtual rank min(hk,l'm') for ANY selected rectangular target subset of l' low rows and m' low cols (all h,k sources). The variable products of unused vertices, if any, are unrestricted for satisfying total equality.

* If h≤l', m'≤k, keep H_i constant over high rows and K_v constant over relevant low cols, vary H_u and K_j as the actual Fourier torus proof. The second term becomes a nonzero suitable constant after subtracting 1. Exact rectangular product-Cauchy rank follows.
* If h>l', m'>k, instead keep H_u constant over the relevant low rows and K_j constant over high cols. Vary H_i and K_v by the SAME Fourier proof with the physical role of row/col transposed IN THE VIRTUAL HYPOTHETICAL MATRIX. In detail relabel virtual dimensions h'=k, l''=m', k'=h, m''=l'; then h'≤l'', m''≤k'. Relabel row effective matrix Y as X' and col effective matrix X as Y'. The first bracket term is now constant and the second term is the multiplicative Cauchy function of the new low-row and high-col products. The exact same Fourier rank result applies to these dimensions. This is a legal different vertex-product witness for the original bracket, and true virtual row/column index permutations preserve rank. It does NOT require physically exchanging the already fixed graph, nor interpreting the earlier fixed K(u,A) one-term specialization as invariant beyond its proved orientation.
* If h≤l', k≤m', both effective matrices may be injective. Take all relevant vertex products with bracket a nonzero scalar common to all entries, or more simply take effective X,Y coordinate injections to witness a diagonal selection of hk distinct rows with nonzero corresponding individual bracket entries. Such nonzero conditions are nonempty open on the full actual vertex-product torus. The latter witness directly gives full column rank and needs no constant matching. 
* If h≥l', k≥m', the symmetric effective coordinate surjections give full row rank, again only needing nonzero corresponding bracket entries.

For the two Fourier cases the total product constraint is satisfiable exactly as before: choose two fixed constants for the constant term with their product ≠γ, set the other two varying product lists as U,V times the respective roots-of-unity powers with U V=γ/λ, then the total equality is a single nonzero power equation for U (or fill any unused vertex). In the exchanged case this is the identical calculation with source/target axis roles relabeled. Every required nonzero denominator/rank condition is therefore a nonempty open in the SAME unrestricted virtual vertex-product/effective variable parameter space. Pull back through the actual connected-graph edge product surjection, then intersect with the genuine curve-label distinctness, local physical rank and prefactor opens as in the original source. Thus all selected rectangular virtual ranks hold generically simultaneously, in all orientations, irrespective of how the actual fixed graph was designed.

Rectangle-plus-one-partial-row rank is the same permutation argument: rank of full rectangle and rectangle with entire added row have expected values by the just-proved all-orientation statement. Select independent added row entries, permute the virtual low-col indices (which preserves the full rectangle) to put them in any specified partial row column set. This permutation changes only the virtual product/velocity witness; its nonempty rank-open then pulls back to the same actual graph. Similarly partial col. No general arbitrary hole-rank theorem asserted.

## 2. Consumption by the actual bounded-deficit theorem

The physical graph construction and mark motions in AOP-Certificate-ActualTransverse-HHOnlyPacking-BoundedResidual-ExactGates.md use only literal integer h,l,k,m, the actual p/q degrees and E≤k etc: they never compare h versus l or m versus k. Its LH/HL strip detector surjectivity is from the actual ineffective tangent polynomial maps under p,q≥C+1, and its HH-only packing detector rank from the literal column availability and actual nodal root divisor argument; these have no virtual orientation hypothesis. The graph reserved-owner incidence and simultaneous scale elimination are likewise independent of this matrix orientation.

The only use of a virtual orientation was obtaining expected rank of T0 on the true complementary rectangle and single partial row. §1 supplies those expected ranks in EVERY orientation. Hence retain literally all the gates of the preceding relaxed physical orientation theorem, but drop its h≤l,m≤k restriction. The same true full tangent lower bound

    r(a+b+C) − [C E_mix+p q C²],  E_mix≤p+1

follows, provided the exact packing holes inequality and all remaining stated graph/width conditions hold. Deleting at most that many whole owners again gives true independent marks within the bounded additive rank loss.

This does not remove degree/graph gates (p+q=M−1, p,q≥max(3,C+1), E≤k, connected graph, reserved-row capacities etc.), does not prove the remaining bounded transverse defect zero, and makes no full AOP/Lean claim. The one-term product-Cauchy proof remains credited precisely in its actual Fourier orientation; here the two-term shared nodal bracket permits a different realizable vertex-product specialization.