# W=(2,2,2): two-owner balanced perfect mixed ranks in all widths

This is an exact small-core structural extension of the general diagonal overlapping-star argument. It relies on the actual one-owner negative-slack width-two theorem and the one-axis terminal, not a finite ambient rank scan.

## 1. A three-dimensional single-vector active lower state

Let the active core be one vector space of dimension3, so its w=2,C=1. Let n,m≥1, one genuine own full point, P−1 external B fibers, Q−1 external A fibers, and exact lower equality
   3 n m=P m+Q n+2,
   1≤P/n≤2, 1≤Q/m≤2.
Thus its expected excess is -1 (one owner contributes C=1 in the inclusive-count convention). The true mixed columns are independent, expected dimension 3 n m−1.

The own tangent gates are automatic: P/n+Q/m=3−2/(nm)<3 and both densities≥1, so both are strictly less than2. Hence H_B=2n−P,H_A=2m−Q are positive integers, at least1=C.

Peel a zero-owner A block when n>m>2, of width q=m/gcd(Q,m)≤m<n, leaving n1=n−q. With u=3−Q/m>1, residual P'=u n1−2/m>n1−1, hence integer ≥n1, and upper density≤2; Q unchanged. The same expected slack -1 and owner gates hold. The removed block is exactly perfect directional-only and has full true rank by the projected theorem (lesser density in [1,3/2]); the common actual opens and direct sum of columns apply as previously. If n>m=2, q≤2 and n1≥2, since n=3 odd forces Q even from the equality and thus q=1. Also u≥3/2 because u>1 is a half-integer. Therefore P'=u n1−1≥n1, and the same recursion is valid. Exchange directions when m>n. Each peel decreases n+m.

If either axis is dimension1, the actual one-axis terminal applies with the same min-rank simple-point argument for the one lower excess: all necessary projected W tangent directions are independent by its H gate, and the remaining true simple marks are chosen independently up to their count, leaving one dimension. If n=m, then n|2, hence n=m=1 or2. The 2×2 case is exactly the accepted width-two negative-slack theorem C=1,k=1 (the proof of which includes this core); H/density gates as above. This terminates the induction and proves the stated all-width lower rank. In particular its coker dimension is exactly one on a nonempty actual rank-open.

## 2. Two true owners in the triple-binary core

Let W=(C²)^⊗3, M=8,w=3,C=2. Take K=2, effective g=4, inclusive direction counts 2P,2Q, external counts 2(P−1),2(Q−1), two genuine own full points. Assume
   4 n m=P m+Q n+2,
   1≤P/n≤3, 1≤Q/m≤3.
Then the actual perfect mixed rank is full, without additional per-owner H gates.

First n,m≥2. Choose two coordinate W centers differing in exactly two of the binary factors, with the third fixed. Their tangent stars of size4 share exactly the two cross words. Assign one cross word to each star as in the actual diagonal overlap proof, leaving two disjoint assigned stars of dimension3. Each owner has precisely one omitted W arm, and one incoming shared-word arm. The complement of their union has two actual standard words, one assigned as outside coordinate to each owner. To fill each outside word choose either n actual B-direction fibers (one per A basis vector) or m actual A-direction fibers (one per B basis vector).

At least one of Q≤2m−1 or P≤2n−1 holds, because both P≥2n and Q≥2m would contradict the exact perfect equation. In the former case fill each outside word using n B-fibers. This is a valid external allocation: the perfect equation yields
   P/n=4−Q/m−2/(nm) ≥ 2+1/m−2/(nm) ≥2,
so P−n≥n≥1. The reduced local counts P'=P−n,Q'=Q have both densities in [1,2] (upper P'/n≤2 from original P/n≤3, upper Q'/m≤2−1/m). They satisfy
   3 n m=P' m+Q' n+2.
All allocated fibers are external; the two real owner labels remain. In the latter case with P≤2n−1 use the symmetric A-fiber allocation to obtain the analogous reduced counts. If both hold choose either.

Each assigned star is a single-vector active core dimension3 with one own point and the above one-unit lower mixed state. Section1 proves exactly independent actual rank with coker dimension one. Its omitted W-arm from the other owner is a prescribed noncenter assigned-coordinate vector tensored with that other owner's actual A/B vectors. By the GL-fixing-center argument in AOP-Certificate-MultiOwner-Diagonal-Overlapping-Stars-CrossArm-ExactRank.md §3, this cross vector can be chosen to have nonzero coker image: a nonzero coker functional cannot vanish on every simple vector with W outside the center line; move such a W vector to the fixed shared word by a GL stabilizing the center. The two augmented rank opens on the common actual local parameters (including the same own A/B labels for their cross evaluation) are nonempty and intersect. Use exactly its physical scaled-chart proof §4: set the unassigned digit change to zero, scale assigned neighbor basis words by ε, other-star unique components vanish in the limit, and the actual omitted W-arm columns remain exact cross coordinate directions. Thus the abstract ε=0 rank is full after the two cross arms and independent filled outside blocks, and polynomial nonvanishing yields a genuine ε≠0 physical rank witness. This proves the state for n,m≥2.

If n=1,m≥2, the equation yields Q/m=4−P−2/m. The density forces P≤2 (P=3 gives <1), so inclusive old B radials 2P≤4≤M−w=5. There are K=2 own points and m≥2 independent owner B labels possible. The exact all-core one-axis terminal theorem applies and fills the perfect state. Exchange axes for m=1,n≥2. If n=m=1 the equality gives P=Q=1, so two own W points and no external labels. At opposite binary triple words their cone tangent Hamming stars of size4 are disjoint and span all8 (true distance3 coordinate witness). This covers every boundary.

## 3. Pure consequence and exact remaining caveats

For pure W222 with other dimensions a≤b, let d=a+b+2 and r=8ab/d integral. If gcd(8,d)=4, the exact perfect grid has K=2,g=4 and n m=d/4. Its per-owner densities P/n=4b/d,Q/m=4a/d are both in [1,3] whenever b≤3a−2; hence §2 gives actual pure full rank r by the grid's common parent opens.

If 8|d, K=1, the previously proved C2 K1 central pure theorem covers the same b≤3a−2, since both 8a/d,8b/d≥2 there. For either class with 4|d and b>3a−2, put k=d−4a=b−3a+2≥4 (positive multiple of4). The near-boundary exact pure gate from the independently accepted arbitrary-base fixed-layer theorem is
   h=N−S−r≤S−2, with N=8a,S=a+2.
Equivalently (2−8a/d)(a+2)≥2. Indeed (2−8a/d)(a+2)=2k(a+2)/(4a+k)≥2 for k≥4. Therefore, within that theorem's exact physical range and with its remaining unbalanced boundary handled separately as usual, the upper-aspect perfect cases of this class are already covered. The latter deduction only consumes that accepted near-boundary theorem after checking its literal scope; it is not an appeal to arbitrary projected rank alone.

The new local result covers K=2 with effective density gates, not K=4 or8, which arise if 4 does not divide d, and not arbitrary nonperfect pure ranks. No numerical sweep, Lean proof, or priority claim.
