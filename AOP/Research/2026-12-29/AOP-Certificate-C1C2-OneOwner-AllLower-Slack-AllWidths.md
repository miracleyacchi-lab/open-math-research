# C=1 and C=2: all one-owner lower mixed states under actual owner/density gates

This theorem closes all lower slacks, arbitrary widths, for the physical cores with w=2 or3. It consumes the direct near-boundary owner-slot theorem, the exact zero-owner peeling and approximate lower strip lemmas, and the accepted C2 perfect owner theorem. No finite rank scan or arbitrary higher-C conclusion is used.

## 1. Literal state and direct boundary

Let W have ambient dimension M and C=w−1∈{1,2}. Up to trivial factors, the possibilities are M=3,4 when C=1; M=4,6,8 when C=2. Let n,m≥1. Use one genuine own full point, inclusive B/A counts P,Q (external counts P−1,Q−1). Assume
    M n m=P m+Q n+C+k,  k≥0 integer, T=C+k,
    1≤P/n≤M−1, 1≤Q/m≤M−1,
    H_B=(M−1)n−P≥C, H_A=(M−1)m−Q≥C.
Then the actual mixed rank is independent of its expected lower dimension Mnm−k.

If either H_B≤T or H_A≤T, the direct actual owner-slot theorem AOP-Certificate-AnyOwner-NearBoundary-HC-Direct-MixedRank.md applies (take K=1, slack k); its projected packet gate is available: for M even the full natural old-density range [1,M−1] is proved, and M=3 has the active-three full range. Thus this case is immediate. If one physical axis is dimension1, the earlier true simple-point terminal applies for a lower count as well: the H gate gives the independent projected owner W tangent, and remaining external simple marks can be chosen independently modulo it up to their specified lower count. Thus handle both axes≥2 subsequently.

Assume both H_B,H_A>T. This strong inequality gives an important density simplification for any split keeping owner slack k1≥0 with T1=C+k1≤T: the residual B inclusive count P' in A width n1 satisfies
    P'−n1 = (H_A n1−T1)/m >0
if positive n1 and Q unchanged. Hence the lower density P'/n1≥1 is automatic, and its upper bound follows from P'/n1=(M−Q/m)−T1/(mn1)≤M−1. Counts are genuine and P'≥1. The other density stays unchanged. This applies to both exact and approximate zero-owner A strips (and symmetrically to B strips). Their discarded directional-only block has density floor/ceil as in the earlier peel proof; here it is always within [1,M−1] for the lower/exact choices because M−Q/m≥1, and the projected packet theorem gives the genuine required independence. Common physical parameter opens ensure the rank implication.

## 2. Unequal widths: C=1 and C=2

Suppose n>m, and choose exact zero-owner A peel n0=q=m/gcd(Q,m), n1=n−q≥1. By the above density simplification this is feasible in counts. Its new H gate is
    H_B'=(Q/m−1)n1+T/m,
a positive integer, with H_A unchanged.

If C=1, this is automatically ≥1, so the exact peel is valid.

If C=2, the only failure is H_B'=1. Put t=Q−m. Then t≥1: t=0 would force T=m and original H_B=1≤T, contradiction to our boundary-excluded hypothesis. The failure equation is
    t n1=m−T,
so m>T. If gcd(Q,m)≥2, q≤m/2 and n1>m/2 force t=1, contradiction gcd(Q,m)=gcd(t,m)=1. Thus q=m, n1=δ=n−m, gcd(t,m)=1. The equation becomes tδ=m−T, and original H_B=t+1>T. Hence t≥T, but gcd(t,T)=gcd(t,m)=1 makes t≥T+1 (here T≥2).

For k=0, use the already independently accepted C2 K1 perfect theorem in its exact gates, so no further step is needed. For k≥1, choose l with 1≤l<m and Q l≡1 modm. Split instead into zero-owner A width n0=m−l and residual n1'=δ+l. By the actual approximate lower peel, the zero-owner block using floor((M−Q/m)n0) B fibers has deficit e=1≤k, and residual owner slack is k'=k−1, T'=T−1. Density/count feasibility follows from original H_A>T as in §1. Since Qδ≡−T modm and Ql≡1, we have Tl+δ=z m for some positive integer z≥1 (no upper bound needed). Consequently the new H_B' is
    (t/m)(δ+l)+(T−1)/m
    = (t z+T−1)/T,
using δ+l=(z m+δ(T−1))/T and tδ=m−T. Since t≥T+1 and z≥1, this is integral≥2. H_A is unchanged. Thus the approximate peel preserves both H gates and density, with smaller owner width and smaller slack, and its zero block is genuinely independent. This closes the only unequal-width obstruction by induction; no perfect mixed strip is assumed when k decreases.

The direction-swapped case m>n is identical.

## 3. Equal widths, C=1

If n=m, exact equality gives n|T, hence n≤T. Adding the two H values gives
    H_B+H_A=(M−2)n+T/n.
For M=3,4 this is at most 2n+T/n ≤2T+1 for 1≤n≤T (for example the convex function attains its maximum at an endpoint, both bounded). Both H values are integers >T under the boundary-excluded assumption, giving sum≥2T+2, a contradiction. Thus the direct owner-slot case already applies. This finishes C1 for all lower k.

## 4. Equal widths, C=2

Again n=m and n|T. The k=0 case is already handled by the perfect theorem. Suppose k≥1, both H>T and m≥2.

If T≥2m, take zero-owner A block n0=1, p0=floor(M−Q/m), residual n1=m−1. The lower strip deficit e=(-Q mod m) is at most m−1≤k (T=C+k and C=2). Density and feasible residual B count are automatic by H_A>T. Its new H_B'=(Q/m−1)(m−1)+(T−e)/m is strictly greater than1 because T≥2m,e≤m−1, so integer≥2. H_A unchanged. Valid approximate peel reduces dimensions/slack.

The other possibility n|T is T=m (thus k=m−2≥1 and m≥3). Write Q=q m+r, 0≤r<m.
- If r=0, use n0=1,e=0. H_B original=(q−1)m+T/m=(q−1)m+1. Since H_B>T=m, q≥2. Then H_B'=(q−1)(m−1)+1≥2. All gates hold.
- If r≥2, use n0=1,e=m−r≤m−2=k. Then H_B'=(q−1)(m−1)+r≥2 and gates hold.
- If r=1, exchange A,B if P modm is 0 or ≥2, and use the corresponding preceding case. The only remaining possibility is P≡Q≡1 modm. But P+Q=M m−1 by equality, so m|3, hence m=3. Then k=1. Choose orientation with larger Q; since M≥4 and P+Q=3M−1≥11 with both residues1, the larger Q is ≥7. Take zero-owner A block n0=2, leaving n1=1. Its lower deficit e=(-2Q mod3)=1≤k, and H_B'=(Q/3−1)+(3−1)/3=(Q−1)/3≥2. All gates hold by H_A>T. This is a valid approximate peel, with residual axis1 and slack0 (already covered).

Every step in this equal-width case is an actual lower or perfect zero-owner strip implication as before. The count of remaining columns in the original state equals the sum of the two local expected counts, so their independent ranks combine by direct sum after the common genuine parameter opens. 

Induction on n+m (using the earlier k=0 C2 theorem as needed) completes C2 for all lower slacks. No unbounded thin family is left for these two small C values. This result pertains to the exact one-owner mixed state with both density and necessary H gates; it does not infer all larger C, arbitrary multiple owners, an unrestricted pure parent secant rank, or a Lean/priority claim.
