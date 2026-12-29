# C=2 one-owner perfect mixed states: gate-preserving peeling and exact active-star seed

This is a new structural mixed-cell result, not a claim of all AOP. Let W be any physical product with sum of projective dimensions w=3, so C=w−1=2. Up to trivial factors its possible dimensions are (4), (2,3), or (2,2,2), with M=4,6,8 respectively. Use the actual two-direction mixed state with exactly K=1 own full point, inclusive counts R_B=P, R_A=Q, external counts P−1 and Q−1. Assume
   M n m=P m+Q n+2,
   1≤P/n≤M−1, 1≤Q/m≤M−1,
   H_B=(M−1)n−P≥2, H_A=(M−1)m−Q≥2.
The last two are the genuine necessary per-owner tangent projection conditions. Then the actual mixed rank is full. Every step below is an exact physical splitting or rank witness.

## 1. A gate-preserving zero-owner peel for large widths

The existing zero-owner peeling source applies with K=1,g=M,C=2. Suppose n>m>2. Attempt A peel n0=q=m/gcd(Q,m), n1=n−q. The positive integer residual P'=u n1−2/m, with u=M−Q/m≥1, obeys P'>n1−1; hence P'≥n1 and both density grades are preserved. It remains to check the necessary H_B' gate
   H_B'=(Q/m−1)n1+2/m
(an integer). It is positive, and if at least2 the peel is valid with all hypotheses preserved.

If H_B'=1, write t=Q−m. Then t≥1, since t=0 would imply 2/m=1 impossible, and
   t n1=m−2.
Reducing the original perfect equation modulo m gives gcd(Q,m)|2. If it were2, q=m/2, so n1>m/2 and the displayed equality forces t=1; then Q=m+1 contradicts gcd(Q,m)=2. Therefore q=m, n1=δ=n−m, and
    t δ=m−2,  gcd(t,m)=gcd(t,2)=1.
In particular t is odd. The original H_B is
   H_B=t n/m+2/m = t+1.
Consequently P=(M−1)n−(t+1) and n=m+δ=(t+1)δ+2 imply
   gcd(P,n)=gcd(t+1,n)=2.
Use the symmetric B peel instead, removing m0=n/gcd(P,n)=n/2. This is strictly less than m because δ≤m−2; the residual m1=(m−δ)/2≥1. The symmetric density argument applies (n>2). Its owner gate is
   H_A'=(P/n−1)m1+2/n.
Since P/n−1=M−2−(t+1)/n>1, using M≥4 and n=(t+1)δ+2, this exceeds m1≥1. It is integral, so H_A'≥2, while H_B is unchanged. This proves that whenever the first gate would fail, the alternate true zero-owner peel preserves all hypotheses. The earlier common nonempty opens for actual directional-only zero-owner cells and the owner cell are used as stated there, not a numerical rank assumption.

## 2. Small widths and termination

If n>m=2, then q≤2 and n1=n−q≥2: the only potentially smaller n is n=3, but reducing perfect equality modulo2 shows Q even, hence q=1 in that case. Since P/n=u−1/n≥1, u>1 and with denominator2 it is at least 3/2. Thus P'=u n1−1≥n1. The original H_B=(Q/2−1)n+1≥2 forces Q≥3, so H_B'=(Q/2−1)n1+1≥2. Again the peel preserves all gates.

When one axis is dimension1, use the actual arbitrary-core terminal theorem AOP-Certificate-Perfect-Mixed-Terminal-OneAxis-And-C1-AllSeeds.md §1 with K=1, which exactly needs the stated H gate on that direction; the other axis automatically has dimension≥1=K. When n=m, reducing perfect equality gives n|C=2, hence n=m=1 or n=m=2. Both orientations of the above peels decrease n+m, so induction leaves only the 2×2 seed (or the already proved one-axis case).

## 3. Exact 2×2 active-star reduction

Let n=m=2. The exact equality is P+Q=2M−1. The density and H gates give P,Q≥2 and P,Q≤2M−4. Since their sum is odd, one is odd and at least3, the other even and at least4 (an even value2 would force the other 2M−3>2M−4). Exchange directions if necessary so P is odd, Q even.

Choose the owner W label to be a true standard pure coordinate word e0. Its W cone tangent coordinate support consists of e0 plus exactly three distinct single-digit neighbor words e1,e2,e3, because w=3. Call their 4-dimensional linear span S, the active star. Every other standard W coordinate word is outside S. The projection of true pure W vectors to S is dominant onto the affine open with nonzero e0 coefficient: choose the actual factor vectors with their base coordinate 1 and the three independent digit perturbation coefficients in the corresponding factors; the star projection is exactly (1,t1,t2,t3), and scaling gives any vector with e0 coefficient≠0. This is a genuine chart fact, independent of the number of core factors.

For (P−3)/2 outside W words, allocate two pure B-fibers on the two A coordinate vectors, filling that outside coordinate word's entire A×B block. For (Q−4)/2 different outside words, allocate two pure A-fibers analogously on the two B coordinates. These integers are nonnegative and sum M−4, precisely the number of outside words. The fibers are external labels (counts reduce by those pairs, not own derivatives). These outside blocks are mutually independent; the fixed owner tangent lies entirely in S⊗A⊗B. Quotienting the filled outside blocks leaves exactly the active W dimension4 state with inclusive counts 3,4 (still one owner, two external B-fibers and three external A-fibers). Remaining actual pure W external labels may have outside components; these are killed in this quotient. Their star projections range over the dense affine open just described.

## 4. Explicit active W4 rank witness

Use formal active basis e0,e1,e2,e3 and actual A basis a0,a1, B basis b0,b1. Put own point e0⊗a0⊗b0. Its actual full tangent in the active quotient consists of all four W directions in the (a0,b0) cell, plus e0 in the (a1,b0) and (a0,b1) cells. These six dimensions are independent. The remaining quotient has coordinate blocks
- (a1,b0): V=span(e1,e2,e3), dimension3;
- (a0,b1): V, dimension3;
- (a1,b1): W4, dimension4.

Choose the two projected external B-fiber labels e1⊗a1 and e2⊗a1. Their four columns fill e1,e2 in the first and last blocks. Remaining dimensions are one first-block coordinate e3, all three second-block V coordinates, and two last-block coordinates e0,e3.

Choose three projected external A-fiber labels:
    (e1+e0+e3)⊗b1,
    (e2+e3)⊗b1,
    e3⊗(b1+b0).
Their a0 columns in the second block are the independent three V projections e1+e3,e2+e3,e3. Their a1 columns in the remaining first/last quotient are exactly the independent triple
   last(e0+e3), last(e3), last(e3)+first(e3).
Thus these six columns fill the whole six-dimensional residual, and the active16 rank is exact. One may equivalently display the triangular pivots of these coordinate lists.

Some displayed active W vectors have e0 coefficient zero, so not all are themselves star projections of the same affine pure chart. This is not used as a claimed physical witness: the explicit rank minor is a nonzero polynomial on the independent active W-vector parameters. Its nonvanishing locus intersects the dense open where every such vector has e0 coefficient nonzero. Choose parameters there, and lift each by the actual pure chart of §3. The owner e0 and the filled outside labels stay fixed. The lifted genuine external labels have exactly the same nonzero rank minor after outside quotient, because only their star projections affect it. This yields an actual physical full-rank witness. All A/B labels used were genuine from the start.

The transpose case is symmetric. Together with the gate-preserving induction and actual one-axis terminal, this proves the theorem for all stated K=1,C=2 mixed states. It does not claim that every pure perfect global format admits a divisor split meeting these gates, that K>1 is handled, or that nonperfect ranks follow. No numerical sweep, Lean validation, or priority claim is involved.
