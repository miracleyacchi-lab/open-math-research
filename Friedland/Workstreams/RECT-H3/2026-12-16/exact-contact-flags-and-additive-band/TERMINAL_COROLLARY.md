
## Corollary: no terminal or order restriction for true splits in the broad balanced range

Suppose A≤B, B≥13, and M_h in {m,m+1} where m=floor(R/A)≥B/2. For each source of residual dimension one with **at least two** nonempty colors, counting waste as a color, any integer distribution of its M_h labels among the allowed targets of K_g≥2 and waste can now be used, subject only to the other graph conditions. We allow reallocation preserving target totals, with no alteration of full edges. A source with only one nonwaste color and no waste remains a single donor subject to its stated tests, notably the odd square exception.

Only sources using M_h distinct nonwaste colors need attention. If two such sources have two common colors, exchange one occurrence of the first color at the first source with one of the second at the second. This keeps the total at each target, makes each source use a repeated color, introduces no forbidden edge, and still leaves several colors since m≥7. The other tests are preserved: each new partial count is at most two, M_h≥K_g throughout, and all such split counts have the generic rank and fractional transversality already proved. Repeat until the remaining exceptional destination sets have pairwise intersections of size at most one. There can be at most two, since three would have union of size at least 3m−3>B≥A.

Put k=B−m. For an exceptional source of M labels and w full destinations,

    M−2 ≤ w(k−1),       M+w+1 ≤ A ≤ m+k.

Hence w≤k−1 and m≤(k−1)^2+2, forcing k≥4 since B≥13. The critical-rank inequality gives C≤RL/(AB−R). Since R/A<m+1 and A≤B, this implies

    C ≤ (2m+2k−2)(m+1)/(k−1) ≤ m².

For the second inequality the difference after clearing denominators is (k−3)m²−2km−2k+2. It increases in k when m≥7; at k=4 use m≥9, and at k≥5 use m≥7. Thus one exceptional set by itself satisfies (T) using its own recipients' labels only.

If two remain then B≥2m−1 by their intersection bound, so k≥m−1. The upper bound for C decreases in k at fixed m, giving

    C ≤ (4m−4)(m+1)/(m−2) ≤ m(m−1),

where the final inequality follows from m²−6m−4≥0 for m≥7. Remove any shared color from the reserved subsets, leaving each at least m−1 recipients. Their own labels already certify (T), and the two reserved subsets are disjoint. This proves the corollary without any bounded computation.
