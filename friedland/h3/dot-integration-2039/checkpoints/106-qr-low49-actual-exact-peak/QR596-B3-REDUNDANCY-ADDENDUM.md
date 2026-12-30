# QR596 B3 arithmetic redundancy and exact partial-B1 scope

Mathematical addendum, no new actual Lean yet. Supersedes only earlier suggestion to prove B3 geometry for the selected596 QR table/fallback rows.

Literal gate 2(k−1)≤a−1 holds for every selected596 row (a≥13,k≤8, min margin2). For any natural w,g, m=L−w and ell=min(k,1+floor(w/2)), original B1=(w+g)[k(k−1)−ell(ell−1)] and B3=(w+g)k[k−1−(b−1−m)_+].

Case w≥2(k−1): ell=k by elementary integer division; B1=0≤B3.
Case w<2(k−1)≤a−1: w≤a−1, with a,b≥1, exactly b−1≤a+b−2−w=m (including Nat trunc), so b−1−m=0, B3=(w+g)k(k−1)≥B1 by Nat.sub_le. This argument does not need w<L (though actual profile does). Thus
   min(B1,min(B2,B3)) = min(B1,B2)
by associativity/commutativity and B1≤B3.

Original convex B115=min(B1 coefficient,B3 coefficient) equals B1 coefficient under that gate as well. Therefore existing original scan/vertex certificates remain applicable using exact B1 and B2 geometric inequalities, no actual B3 geometry needed. Extra lower 49 prefix extension remains required because alwaysDelta may be weaker than original δV, not changed by this note.

Using only B2 plus alwaysDelta49 the remaining small w<2(k−1) scalar pairs are exactly same six formats/11 pairs (k5,w6/7), even if B3 not used. High w proof uses native full actual strong50. See QR-PARTIAL-B1-FIRST4-OF5-PHYSICAL-REINDEX.md for exact list and intended alternative partial actual sum rank, not computed rank witnesses.

Lean source candidate QRB3Redundant2039.lean SHA87a07f6525db4ccea8d5bc37f8b05e48e7ae9b92cd835f6e943875ad41abf9f2. Generic Nat proof and min identity only. Actual strict/K test pending; use after necessary original live49/FA slots. No count, no true FA guard closure asserted.
