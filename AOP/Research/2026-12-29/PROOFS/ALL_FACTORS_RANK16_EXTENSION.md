# Additive all-order fixed-rank extension: through rank 16

This uses the preceding exact rank-14 result and its two Python proof-checking files. No previous accepted arithmetic, H3, or Lean object is modified. The same monotone anchor method covers all sorted formats at ranks 15 and 16 with only two additional exact selected minors; the other anchors are consequences of the grouped-basis lemma or the large-last-axis terminal. No assertion of a finite proof for all ranks is made.

The overall arithmetic coverage is exhaustive by §8 of AOP-AllFactors-ExactSplit-Obstruction-Coupling.md: a factor dimension ≥ s gives the exact slice formula; if the order k≥7, binary nondefectivity at s≤16 follows from CGG and extensions (2^7/8=16, then increasing). For k=5,6 and largest dimension ≤ s−1, enumerate all sorted integer tuples, then use componentwise dimension-increase monotonicity for subabundant anchors and dimension-decrease for filling anchors. A genuine exact rank at an anchor is used, never a generic rank estimate as independence.

## Additional known and proved anchors

Each anchor (shape;s) has exact affine rank min(N,sD). The grouped proof inserts s=d*t points into d independent basis slices of the distinguished axis; if the lower factor product has t independent tangent spaces, all rows get t such tangent spaces and (d−1)t generically independent simple vectors, with dimension min(M,t(L+d)). Common-site openness is as in §5 of the previous proof.

| Anchor | Proof |
|---|---|
| (2,2,2,3,9);15 | Group along 3 with t=5; leaf (2,2,2,9);5 maximum-axis formula (M=8,L=3). |
| (2,2,2,4,6);16 | Group along 4 with t=4; leaf (2,2,2,6);4 maximum-axis formula (M=8,L=3). |
| (2,2,2,5,5);16 | Group along 2 with t=8; leaf (2,2,5,5);8 by AOP Proposition 4.7, which settles the (P¹,P¹,P⁴,P⁴) family at ranks ≤8. |
| (2,2,3,3,5);16 | Group along 2 with t=8; leaf (2,3,3,5);8 exact selected subabundant 80×80 integer minor in new checker. |
| (2,2,3,4,4);16 | Group along 4 with t=4; leaf (2,2,3,4);4 by AOP Theorem 4.6 (outside its exceptions). |
| (2,3,3,3,3);16 | Group along 2 with t=8; leaf (3,3,3,3) perfect at 9 by AOP Corollary 5.5/Example 5.6 or the ternary Hamming perfect code. |
| (2,2,2,3,10);16 | Group along 2 with t=8; leaf (2,2,3,10);8 maximum-axis formula (M=12,L=4). |
| (2,2,2,3,8);15 | Group along 3 with t=5; leaf (2,2,2,8);5 max-axis formula (M=8,L=3). |
| (2,2,2,4,5);15 | Group along 5 with t=3; leaf (2,2,2,4);3 AOP Theorem 4.5 (not a listed exception). |
| (2,2,3,3,4);15 | Group along 3 with t=5; leaf (2,2,3,4);5 AOP Theorem 4.12 (not a listed exception). |
| (2,2,2,2,2,5);16 | Group along 2 with t=8; leaf (2,2,2,2,5);8 is the floor implied by the exact upper rank 9 and invariant excess-one transfer already proved in §7. |
| (2,2,2,2,14);15, (2,2,2,2,15);16 | Large-last-axis surjectivity with M=16,L=4, s≥max(d, M−L), s≤M. |
| (2,2,2,2,2,4);15 | New actual 128×128 integer minor from the new checker, certifies full rank. |

Primary sources: AOP https://arxiv.org/pdf/math/0607191 (Theorems and propositions numbered exactly as cited), CGG https://arxiv.org/pdf/0809.1701 (Theorem 4.1). No bibliographic novelty claimed.

## Verification and theorem

Run AOP-AllFactors-Rank16-Extension.py beside the exact rank14 certificate and its coverage checker files. The selection uses actual integer factor vectors, exact chosen columns and rows, Bareiss determinants, and verifies all arithmetic coverage checks. Actual Python execution terminated exit 0: new anchors (2,3,3,5);8, rank80; (2,2,2,2,2,4);15, rank128; 24,752 reduced sorted formats at rank 15 and 35,700 at rank 16. In addition to the earlier 42,400 through rank14, that is 102,852 reduced rank-format obligations discharged by a finite explicitly justified monotonicity cover, not 102,852 independently computed Jacobians. These results prove all balanced formats k≥5, s≤16; unbalanced exact dimensions are given by the already proved maximum-axis formula and saturation. The full AOP conjecture and Lean verification remain open.
