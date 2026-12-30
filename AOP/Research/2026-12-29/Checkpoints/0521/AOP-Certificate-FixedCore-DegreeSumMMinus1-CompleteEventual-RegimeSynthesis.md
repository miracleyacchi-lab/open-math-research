# Fixed physical core: complete eventual degree-sum M−1 classification across growing and bounded count regimes

This is a synthesis of independently accepted actual mathematical results for fixed physical Segre core W of at least two nontrivial factors. It introduces only the exact count-regime exhaustion and the elementary q=0 flattening-side rank calculation. It is NOT the degree-sum M−2 integer-density theorem, arbitrary varying-core theorem, or a universal AOP/Lean completion claim.

## 1. Literal setup and exact theorem

Let W=⊗ V_i with fixed dim V_i≥2, at least two factors, M=∏dim V_i, w=Σ(dim V_i−1), C=w−1≥1. Append two actual vector dimensions a,b→∞. Let r be either literal adjacent critical integer floor or ceil of Mab/(a+b+C). Define p=floor(r/a),q=floor(r/b),h=r−pa,l=a−h,k=r−qb,m=b−k, Δ=Mab−r(a+b+C). Assume the literal degree sum p+q=M−1.

For p,q≥1, actual affine tangent rank equals min(Mab,r(a+b+C)) for all sufficiently large a,b in this scope (fixed W). The proof consumes the exact earlier all-four-counts-growing and bounded-phase results at their stated gates, plus q=1/p=1 near-unbalanced coverage. If one degree is 0, the shape is in the separate classical unbalanced side and actual determinantal rank is given in §4; no nondefectivity claim for that defective region. Each critical integer is classified separately; to assert all ranks in a particular format both adjacent must be covered, possibly by separate phase results.

## 2. Exhaustion of all count regimes for p,q≥2

Here physical W with C=1 would be only dimensions (2,2), M4, so p,q≥2 impossible with sum M−1: C≥2. The critical ratios imply a,b comparable, since r/a∈[p,p+1), r/b∈[q,q+1) with p,q≥2, hence ρ=b/a bounded above and below strictly from zero. Exact arithmetic from p+q=M−1 gives
    Δ=a m−b h−r C,
    m−ρ h=(Δ+r C)/a=O_W(1),
    k−ρ l=−(Δ+r C)/a=O_W(1).
The O_W(1) follows |Δ|<a+b+C, r/a≤M and comparable axes. Thus h bounded iff m bounded along the given subsequence; l bounded iff k bounded. They cannot both be bounded simultaneously since h+l=a and k+m=b→∞.

Take any infinite sequence of hypothetical failures with a,b→∞ in the literal degree-sum scope and p,q≥2. There are finitely many p,q, so pass to fixed p,q. Either min(h,l,k,m)→∞ along a subsequence, or the minimum is bounded on an infinite subsequence. In the latter case pass to one fixed bounded member among the four; its paired count is also bounded and, after fixing the finite integer counts, all other counts tend∞. Thus the ONLY possible patterns needed are:
(i) all four h,l,k,m→∞;
(ii) h,m bounded, l,k→∞;
(iii) l,k bounded, h,m→∞.
There is no fourth pattern with one unmatched bounded count, and no additional oscillating case: subsequence exhaustion applies to any infinite failure sequence.

For (i) physically order a≤b, so p≥q. Consume exact `AOP-Certificate-FixedCore-AllGrowingDegreeCounts-NonintegerIntegratedCorollary.md` (independent audit/provenance through checkpoint0499). High local degrees p,q≥C use central integrated exact orientation/seam closure (checkpoint0439 source and 0440 independent audit), boundary p or q=C checkpoint0443 and degree-two ownerwise split-star W=(2,3)/(2,2,2) checkpoint0446. For q<C consume actual uncapped mixed/HH local square and multilayer closure as in that integrated growing-count note (including endpoint approach with h/m=o(a) or l/k=o(a), all counts still tending∞). No compact strict angle assumption beyond the exact proven growing-count theorem.

For (ii):
- If q<C, physical M≥2C+2 implies p≥C+2≥5, hence p−3>p/(q+1). The accepted `AOP-Certificate-FixedCore-BoundedMixedSign-StationaryLL-FiniteMaskInterface-BothCritical.md` applies with its exact cyclic finite-mask, stationary occupied LL, product-map, pole and highrow selection conditions. It includes both signs, E≥0 and E<0, B≤0 upper/perfect.
- If q=C, p≥C+1 by same M bound, consume its accepted stationary-ordinary high-q extension `AOP-Certificate-BoundedMixedSign-StationaryOrdinary-HighQ-NoGraphSurplusGate.md`, which removes strict moving graph surplus requirement at smaller p and handles finite mixed masks.
- If q≥C+1, irrespective p≥2, consume independently accepted `AOP-Certificate-BoundedMixedSign-AllHighQ-LowP-LastEta-ActualBothCritical.md`, with actual lowcolumn spare derivative `AOP-Certificate-LowColumn-LastEta-ActualLLHL-SpareDerivative-Uniform.md` and immutable retained-pivot divisibility/B≤0 clarification. This covers p<C, p=C, p>C in this high-q range without needing the earlier narrower p2 or p=C paths. LL missing transverse rows and HL missing p-side directions are actual last-η derivatives, HH full C via distinct inside targets; all required actual mask supports and pole limits verified. B≤0 included.

For (iii) transpose actual final axes, swapping p↔q, h↔k, l↔m, which brings precisely pattern (ii) with degrees still ≥2. No requirement order a≤b for bounded sources, so legal. Cases q<C/q=C/q>C check the TRANSPOSED q and p, and physical M inequality still holds. Hence every infinite failure sequence contradicts one exact earlier theorem. This proves existence of eventual fixed-W threshold for this degree-sum phase, but does not compute its uniform numeric value (prior theorems may use implicit sufficiently-large-width constants). No claim for arbitrary W varying with a,b.

## 3. Positive smallest degree 1 (both orientations, all count regimes)

If q=1 then p=M−2. Use base W×C^a, N=Ma, S=a+C≥5 eventual, ≥3 nontrivial factors. Its exact layer h_layer=N−S−r=l−C. If l>C then 1≤h_layer≤S−2, and immutable checkpoint0250, commit 37b050ba42354c2f1fe9eebfd975023f443ec60e, `AOP-Mixed-Diagonal-ThreeType-AllResidues-NoWidth-Independent-Audit-20261230.md` and exact coverage note explicitly cover EVERY such actual layer and last width without omitted exception. If l≤C then r≥N−S and q1 gives r≥b: pure basis slices with each last basis direction having an owner, actual tangent S+1 plus other r−1 independent radials fill N because S+r≥N. This is the elementary actual full rank proof in accepted `AOP-Certificate-FixedCore-PQSumMMinus1-Q1-ExactEndpointCoverage.md`, including perfect lower boundary. If p=1 transpose. Both 1 would force M=3, impossible physical W. C=1 physical W=(2,2) thus all possible positive degree pairs covered here as well.

## 4. Degree 0: exact classical unbalanced flattening side in this degree-sum

If q=0 then p=M−1, r=(M−1)a+h with h≥0, r<b. Base N=Ma, S=a+C as above. Thus r≥N−S+C>N−S, and r<N because p=M−1 and h<a. Its actual flattening upper bound is affine dimension r(N+b−r) from N×b matrices of rank≤r. This bound is attained by actual pure basis slices: choose r generic actual base pure points, assign to r DISTINCT last basis coords among b. Each occupied slice contains its own true base tangent plus all other r−1 pure radial lines, fills N since S+r≥N (common actual generic slice opens). Every unoccupied slice contains the r independent actual simple radials, rank r. Total rN+(b−r)r=r(N+b−r). Thus actual rank precisely this classical determinantal value, not expected nondefectivity. Since r>N−S, r<min(N,b), this is strictly below both ambient and r(S+b). Also b>N−S: otherwise real rank R*=Nb/(S+b)≤N−S, both adjacent integers ≤N−S, contradict r>N−S. Thus shape lies in classical unbalanced regime (Abo–Ottaviani–Peterson, arXiv:math/0607191v3 Proposition 4.3 / Theorem 4.4). If p=0 transpose. Both 0 impossible for fixed M≥4 and sum M−1. This is classification of these degree-0 critical ranks, not an exceptional-case counterexample to AOP.

## 5. Remaining genuine global scope

For fixed W and comparable large a,b, since r/a+r/b=M−O_W(1/(a+b)), possible sums at sufficiently large widths are M−1 and M−2. The present synthesis closes entire M−1 phase (including 1 and correctly treated 0). Degree-sum M−2 has l,m both bounded (since low fractions both tend 1), integer-density affine offsets P+Q=M with P=p+1,Q=q+1 and Pa−Qb=l−m; normalized multiples and many subclasses are separate results by the packet-lifting lane. No inference for arbitrary affine offsets/general low P,Q in that phase, varying core, or noncomparable global formats from this theorem alone. Those are genuine remaining AOP obligations. 
