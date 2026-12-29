# Exact arbitrary chosen-axis block-consumption semigroup and primitive residuals

Status: exact reduction and obstruction lemma. This is neither a rank proof for unmatched blocks nor a proof that any arithmetic root is defective.

Let chosen vector axis have dimension c≥2, other Segre ambient M and projective sum L>0. With γ common pure-direction points, write s=ct+j (0≤j<c), q=M−γ−t(L+c)−j, parent room R=cq−jL. A coordinate partition of the chosen axis into positive dimensions d_i summing c and full mark counts d_i t+e_i (integers e_i summing j, usually 0≤e_i≤d_i) gives actual local common pure budgets
γ_i=γ+(c−d_i)t+j−e_i.
Each local state has exactly M−γ_i=t(L+d_i)+q+e_i, so the effective q is unchanged, and room R_i=d_i q−e_i L. Complementary subspace ranks sum because all actual outside full marks contribute their true common directional fibers, and simultaneous nonempty opens pull back from local tuple projections.

For lower parent require every R_i≥0; for upper require every R_i≤0. Since ΣR_i=R, these are the exact same-sign conditions. To use proved terminals, define an allowed integer block pair (d,e) when its theorem is valid with that actual γ'=γ+(c−d)t+j−e_i (here e_i=e), and local sign as required. Examples on lower side: e=0 grouped; d=1,e=1 only q≥L (or its exact lower sign); d=2,e=1 audited mixed binary; d=3,e=1 existing arbitrary-axis one-extra lower when its gates hold; d=3,e=2 audited reflexive/endpoint theorem under its gates; arbitrary d,e=1 previous one-shared lower; etc. Do not mark a pair allowed without the exact terminal's size, h, q, and common-budget checks. Upper uses its own corresponding signs and distinct terminal gates, not lower proofs by rounding.

For the finite candidate set d≤c,e≤j (and any explicitly permitted e outside the usual nonnegative block convention must retain valid mark count), complete integer search for nonnegative e is the simple DP:
Reach[0,0]=true;
Reach[u,v]= OR_{allowed(d,e), d≤u, e≤v} Reach[u−d,v−e].
Every transition reduces positive u, so termination is exact. Backtracking gives a true block partition if Reach[c,j]; conversely any legal partition yields a DP path by summing its pairs. This is the complete coverage of this fixed grouped+offset nonnegative-block terminal consumption, not a universal AOP rank algorithm; it does not include arbitrary negative e or more general geometric coupling. The primitive obstruction below applies even to unrestricted integer e and arbitrary valid block mark allocations, not only this DP.

## Primitive no-split obstruction

For any proper block 0<d<c and integer e in any valid allocation, compute
c R_d = d R + L(dj−ce).
For a lower same-sign split, R_d∈[0,R], so |L(dj−ce)|≤(c−1)R. For upper same-sign split, R_d∈[R,0], yielding |L(dj−ce)|≤(c−1)|R| as well. Therefore if
L > (c−1)|R|,
then dj=ce exactly. If gcd(c,j)=1, no proper such d exists. Grouping any proper multiway same-sign partition into one block vs the rest proves the same obstruction to arbitrary multiway partition. If g=gcd(c,j)>1, all proper blocks must have d multiple of c/g and e matching (d/c)j; the smallest primitive pair is (c/g,j/g). This includes exact perfect room R=0 for any L>0. It expresses why finite small denominator terminals cannot exhaust near-perfect primitive offsets; a first split along this chosen axis is impossible even if all its candidate leaf theorems were known. Splitting another original factor may still succeed, so this is only an obstruction for the selected axis (unless verified on every axis).

In particular after mixed binary (2,1), ternary (3,1),(3,2), and arbitrary one-shared blocks are available, the first primitive dense-extra star not supplied by those terminals is (c,j)=(4,3). For room R=0 or1 and L>(4−1)|R| no proper same-sign chosen-axis split exists. The actual coupling task is three full shared marks of a 4-vector-axis, not another recurrence over independent ternary children. More generally every coprime pair with j≥2 and c−j≥1 can leave such a primitive near-perfect residual. For j=c−1 its star deformation has exactly c−1 active extra points and a common quadratic site; proving that case does not alone cover all primitive slopes, e.g. (5,2) or (5,3), so general simultaneous marks/axis supports eventually matter.
