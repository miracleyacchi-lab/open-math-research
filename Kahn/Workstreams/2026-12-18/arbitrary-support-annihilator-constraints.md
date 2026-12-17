# Arbitrary column support: deletion constraints
Status: partial proof, not formally verified; novelty unverified.

Use the setup of column-support-and-block-reductions.md: normalized column support s>=3, residual ring S, G, W, K=Ann(G), affine-independent images b_i of B_i in S_1/W. Minimality prohibits products of <=s-1 independent directions modulo W in K.

## No individual normalized residual form lies in K
If B_i belongs to K, then B_i belongs to W by minimality. The other s-1 images b_j are independent, since b_j=b_j-b_i. But e_{s-1}(B) belongs to K and modulo K equals product_{j!=i} B_j. This contradicts minimality. Thus G B_i !=0 for every i, for arbitrary support s.

## Unique relation and deletion products
The b_i span the (s-1)-dimensional quotient and have unique relation lambda up to scalar. Sum lambda_i !=0 by affine independence. For each i with lambda_i !=0, the other s-1 images are independent; hence P_i=product_{j!=i} B_j does not belong to K. Nevertheless sum_i P_i=e_{s-1} belongs to K. In S/K each B_i P_i=0 (e_s=0). Multiplying the sum relation by B_i also gives sum_{j!=i} B_i P_j=0. These are necessary constraints, not a contradiction.

## Support four: a further conditional exclusion
Suppose B_1+B_2 and B_3+B_4 both belong to K. Then their sum belongs to K, already excluded by the prior support-four lemma. More generally no nonempty subset of normalized residual forms can have its entire set of individual forms in K, by the first lemma. No unconditional support-four exclusion is obtained.

## Scope
The new deletion lemma holds for arbitrary support and dimension under the minimal-counterexample hypothesis. It does not exclude dense counterexamples. No literature search or Lean verification performed in this checkpoint.
