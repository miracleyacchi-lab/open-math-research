# All actual critical ranks along noninteger density n+1/q affine rays (virtual short blocks)

30 December 2026 JST. Arithmetic and slight upper-proof extension of `AOP-2-VirtualShortBlocks-SharedAmbientRight-ExactMixedDegree-AllSignTransfer.md`. This gives an entire fixed affine rational ray, all sufficiently large compatible integer formats, not just perfect seeds. No reliance on packet propagation, physical block rounding or partial donor. Conditional only on the exact general virtual-module theorem and the upper extension proved below; independent audit pending.

## 1. Theorem

Fix integers n≥2, A≥n, m≥2; a=n+A, q=m+1, P=q n+1, Q=q A−1. For every sufficiently large integer pair (b,c) satisfying
    c = P(b+a−2)/Q  (integer),
all true tangent ranks in C^a⊗C^b⊗C^c are expected. Axes may be permuted; b need not the smaller wide axis. This is the fixed affine line with expected rank exactly
    R* = abc/(a+b+c−2) = P b/q = n b+b/q.
Hence true critical ranks n b+floor(b/q), n b+ceil(b/q). Proof applies to all sufficiently large such integer points, not just b divisible by q. There are infinitely many perfect compatible points: q|b and Q/gcd(P,Q)|b+a−2, congruences solvable because gcd(q,Q)=1. Particular rays may overlap earlier accepted research, no claim universal AOP.

## 2. Upper injectivity extension: no full high-diagonal rank needed for a deliberately easy pool

The virtual theorem's lower proof needs literal high diagonal full row, but in an UPPER proof one may let a high pool H omit the high-diagonal witness gates altogether if
    ℓ_{Hp}=M_H E_p≤min(cap_p,z−2M_H) for each type p,
    Σ_p ℓ_{Hp}≤w.
Then its actual leading necessary high projection is injective on the entire limiting low-kernel tuple ⊕_{j∈H,p}R_{j,p}, BEFORE imposing high literal diagonal. Indeed choose reserve labels outside its own/neighborhood data; the same true Q support and typewise private-pole evaluation gives full rank M_H E_p on each type (no high diag constraints needed), total coordinate quotient injective by virtual matroid capacity lemma. This is a nonempty rank open for the LINEAR extended leading divided-difference map on these full tuples. On actual literal high-diagonal-free tuples its equality to the true necessary projection is already proved (repeated high-node aggregate top term cancels). At arbitrary other pools use prior upper gates: literal high diag onto, their residual injective by moment map. All pool rank opens meet one common Q, because leading map separates by H for every Q (high derivative support only assigned target), and virtual type geometry actual.

For clarity, upper sufficiency does NOT silently assume full high-diagonal row rank or exact moving kernel dimension. Suppose at arbitrarily small nonzero X perturbation δ the actual homogeneous literal-diagonal-free module contains a nonzero vector whose residue-moment rows vanish. In fixed reduced homogeneous basis chart near grouped X, normalize coefficient vector to norm1 and pass to a subsequence limiting to norm1 vector at δ=0. Split off invertible baseline diagonal minor and substitute its exact homogeneous constraint, as usual. Its remaining diagonal rows vanish at δ=0 on this moving baseline kernel; divide them by δ and take limit. Thus limiting vector lies in exact direct low kernel ⊕R_{j,p} and satisfies actual leading high literal diagonal rows. The exact arbitrary-Q necessary high projection vanishes on actual vectors by moment necessity. It has an analytic linear extension in the actual coefficient chart: in the formula for a_l use a rational left inverse of U(t_l) on a fixed full-rank chart (equal to actual coordinates whenever literal top diagonal holds). Choose at grouped X its high rows as projections supported on high groups, so baseline high map zero on every grouped low-source coefficient tuple; e.g. invert a pivot row per grouped generator whose coefficient nonzero at that evaluation node. Such pivots exist even at a node in its own group (the corresponding grouped generator's coordinate there is nonzero derivative product). Thus extension divided by δ has the true first-order high projection limit, with no contribution from unknown source coefficient lift. Equivalently use exact first-order derivation already proved; repeated-node extra terms vanish on limiting literal high-diagonal-free tuples. The limiting vector must be killed by all necessary leading high rows. But combined leading high diag+projection is injective over all pools by preceding rank-open proof, including easy pools on their larger tuple spaces. Contradiction to norm1. Therefore for small generic actual δ the true moment map on homogeneous diagonal-free domain injective. The exact residue-moment criterion then gives zero actual conormal for genuine conic perturbation. This establishes the upper extension even if omitted high literal rows do not attain full row rank. No assumption of equality of an approximate source space with actual kernel.

## 3. Virtual dimensions and uniform large-width capacities

For either critical rank write h=R−bn, z=b−h. Then h=b/q+O(1) and z=m b/q+O(1). K=A c−R and w=c−K. At exact R* one has
    q K*−c=P(a−2).
At floor or ceil K=K*+O(1). Thus K=c/q+O(1), w=m c/q+O(1).
Choose K_p balanced integer parts of K/n (differ≤1), s_p=2K_p, and assign high extra type counts h_p balanced parts of h/n. Choose any high labels consistent (one extra type per high group). Then
    K_p = P b/(n q Q)+O(1),
    r_p=b+h_p = P b/(n q)+O(1),
    w/n = m K_p+O(1).
All O(1) constants only fixed a,n,m. In particular Σ s_p=2K≤c eventually (q≥3), s_p≥2K_p, K_p>0, E_p=K_p−(a−2)>0. The actual virtual private capacity T_p=(2A−1)K_p≤r_p eventually because
    r_p/K_p→Q=q A−1>2A−1.
Similarly cap_p=r_p−2(A−1)K_p satisfies
    cap_p−m K_p=[(m−1)(A−1)]K_p+O(1)→+∞.
Reserve availability for any bounded M_H≤m+1 has
    z−2M_H−m K_p →+∞,
since z≈m b/q and K_p/(b/q)→P/(n Q)<1. The latter strict inequality follows n(A−1)q>n+1, true A≥n≥2,q≥3. Thus both cap_p and availability exceed m K_p by a linear margin for large b, uniformly all H,p. Efficient high diagonal witness has m0=ceil((a−2)/(d+1))=2: d+1=A−1≥n−1>0, and a−2=(A−1)+(n−1), so ratio in (1,2]. All E_p≥e_{Hp}(d+1), s_p≥2 m0+e_{Hp} for large b, and all high residual dimensions M_H E_p−A_{Hp} nonnegative whenever M_H≥1. Only M_H=1 lacks efficient donor count.

## 4. Exact scalar high pool signs at each critical rank

Write b=q u+j with 0≤j≤q−1=m. At floor h=u, z=m h+j. Give j high targets M_H=m+1 donors and all others M_H=m; enough high targets for large b, total correct. For j=0 (perfect) all size m. At ceil for j>0, h=u+1, z=m h−(q−j). Give q−j targets M_H=m−1 donors, others M_H=m; total correct. All M_H positive. Perfect floor/ceil identical.

For regular M=m pool its residual dimension after all high literal diagonal rows is
    ρ_H=mΣ_p E_p−Σ_p A_{Hp}
        =m[K−n(a−2)]−(n+1)(a−2).
Thus
    ρ_H−w=q K−c−P(a−2).
At floor this is EXACTLY j, because q(K−K*)=j. At ceil j>0 exactly j−q. At size m+1 pool floor add Σ E_p>0, hence positive; at size m−1 pool ceil subtract Σ E_p>0, hence negative. Thus all total high pool signs exactly correct, regardless integer K_p or h_p distribution. No separate physical block signed-room agreement imposed.

## 5. Reserve allocations and final signs

For ordinary size m pools, ρ_{Hp}=m E_p−A_{Hp}≤mK_p and grows. Their total ρ_H≥w on floor, ≤w on ceil; because cap_p and available low labels exceed mK_p, choose any ℓ_{Hp}≤ρ_{Hp} summing min(ρ_H,w) (take all then reduce arbitrarily if floor). Efficient high diag gates valid M=m≥2. For larger size m+1 floor pools, each ρ_{Hp}≥m K_p+linear-positive margin, while desired w/n=m K_p+O(1) and cap/availability likewise margin. Choose balanced ℓ_p parts of w/n, total w, all within bounds for large b. Efficient high diag gates also valid. Perfect pools all regular and choose exact ρ_H=w, proving actual perfect independence and fullness.

For smaller size m−1 ceil pools when m≥3, efficient high diag valid M≥2, each ρ_{Hp}≤mK_p and ρ_H<w; reserve ℓ=ρ full, capacities satisfied. When m=2, smaller pools have M=1. Use the easy upper injection extension of §2 with ℓ_{Hp}=E_p≤K_p≤mK_p; total Σ E_p=K−n(a−2)<w eventually since K/c→1/3, w/c→2/3. Thus these easy pools injective on whole low residual without needing high diag full row. All other pools satisfy original upper theorem; common Q rank opens and leading high separation gives full upper.

Floor independence and upper fullness thus proved at their actual integers for all sufficiently large compatible (b,c) on this fixed affine ray; all ranks follow by deletion/append. This is a direct genuine tangent construction for arbitrary fixed a=n+A≥4 and every m≥2, including many nonintegral base densities. It does NOT establish every rational noninteger density or arbitrary aspect interval.