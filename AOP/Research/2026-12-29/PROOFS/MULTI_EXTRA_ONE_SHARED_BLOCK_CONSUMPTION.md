# Direct block consumption of the one-shared LOWER and UPPER theorems for multiple extra marks

Status: exact AOP specialization corollary conditional on the unified one-shared theorem. This is not a proof of arbitrary multi-shared ranks with interacting marks.

Use the chosen c-axis (c≥2), other-factor quantities L,M,h,e2 as before, and common directional budget γ only in this axis. Assume the common size hypotheses M≥(L+2)^4, h≤L/4, and consider a critical rank
s=ct+j, 0≤j<c, t≥e2.
Put q=M−γ−t(L+c)−j, so the global room is R=cq−jL. A genuine split of this axis into block dimensions d_i, assigning each block d_i t+ℓ_i full marks (ℓ_i nonnegative integer, Σℓ_i=j), produces common directional budget γ_i=γ+(c−d_i)t+j−ℓ_i. The exact effective dimension in that block is
M−γ_i=t(L+d_i)+q+ℓ_i,
and the block room is R_i=d_i q−ℓ_i L.
These identities preserve the actual AOP mixed-state counts, not an approximation. Simultaneous nonempty opens in the shared mark data justify the direct-sum rank connection for same-sign rooms. We use only ℓ_i=0 or 1 here.

**Zero-extra blocks.** For ℓ_i=0, take t full marks in each of its d_i basis slices with the other block marks and γ_i contributing simple pure lines. t independent generic Y tangents and all those genuine generic pure lines give expected dimension in each slice, nominal room q. In particular a zero-extra singleton is always available; if q≤0 such a block fills as well. For t+1 tangents used below the same stationarity bound applies.

**One-extra blocks.** For ℓ_i=1, effective M−γ_i=t(L+d_i)+q+1. A block with d_i=1 is a singleton and its generic span is exact as above using t+1 independent Y tangents and common simple lines; a block with d_i=2 is the mixed binary terminal; d_i≥3 can use the unified one-shared gate
h≤q+d_i−3,   L≥max_{2≤k≤d_i−1} k(q+d_i−k).
If q≥d_i−3 the maximum equals (d_i−1)(q+1). These conditions prove full lower or upper ranks in that block according to the sign of d_i q−L, with actual t grouped + one shared mark.

## Lower multiple-extra criterion

If R≥0 and j≥1, then q>0. Let d_min=ceil(L/q). Choose j active blocks each of dimension d_min, each with ℓ=1, and any remaining axes as zero-extra singletons. This is legal exactly when c≥j d_min. Each active block is subabundant since d_min q≥L, and zero-extra blocks are subabundant since q>0. The active block theorem is available automatically for d_min=1 or 2 (binary uses effective t'≥t if the quotient remainder at rank s is larger; t≥e2). For d_min≥3 require the displayed one-shared gate; in the common regime q≥d_min−3 the gate reduces to h≤q+d_min−3 and L≥(d_min−1)(q+1). Then every block is independent and the original lower s independent.

Among partitions assigning exactly one extra to each active block and no extras otherwise, the integer condition c≥j ceil(L/q) is necessary for same-sign lower rooms, because every active block must have dimension at least ceil(L/q). When the simpler one-shared gate applies to d_i≥3, requiring (d_i−1)(q+1)≤L≤d_i q forces d_i=ceil(L/q) (since d_i−1 < L/q ≤ d_i). Thus the stated minimal active size is natural, not a heuristic optimization.

## Upper multiple-extra criterion

If R≤0 and q≤0, every balanced singleton (with t or t+1 full points) fills, giving the original upper rank. If q>0, a zero-extra block cannot fill, so partition all c axes into j positive dimensions d_i and one extra in each. Necessarily every d_i≤floor(L/q), and suffices that all those one-shared upper states are covered by their gates. For instance, if q≥h and q≥d_max−1 where d_max=floor(L/q)≥1, then every size 1≤d≤d_max is covered: dimensions 1,2 separately, while for d≥3 the gate maximum equals (d−1)(q+1)≤d q≤L and h≤q+d−3. If c≤j d_max (and j≤c), one can partition c into j sizes in this range. Each block fills on the same-sign superabundant side, so the actual upper s fills. More generally use any explicit partition whose d_i satisfy their exact gates, not the simpler global q bound.

## Pair adjacent critical ranks and divisibility

For lower (j,q), the upper becomes (j+1,q−1) unless j=c−1, when the upper is a full grouped next multiple and fills directly. Apply the two criteria above to prove both ranks, or transfer if positive lower room≤3 or upper overshoot≤2. For perfect lower room R=0 there is only one critical rank; if j divides c, every active block dimension d=c/j has d q=L exactly and their one-shared perfect proofs apply whenever their gates hold (e.g. q≥d−1 and q≥h at large L). For near-perfect nonzero room the same divisibility gives lower coverage whenever the d_min gate holds (c≥j d_min follows from q≥jL/c); upper coverage is a separate exact inequality, particularly easy when q−1≤jL/c and all corresponding upper gates hold.

If j does not divide c and the lower room is tiny, often j ceil(L/q)>c: no same-sign partition into one-extra active blocks can then exist. This is an actual integer obstruction to this restricted partition scheme, not evidence for defectivity and not solved by calling each block's marginal proof independently. Truly mixed-sign or interacting multi-shared tangent maps remain necessary to close such remainders.
