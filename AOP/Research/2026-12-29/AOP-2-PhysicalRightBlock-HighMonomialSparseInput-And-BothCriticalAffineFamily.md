# Sparse high monomial inputs; actual both critical ranks on a noninteger affine family

30 December 2026 JST. Exact arithmetic consequence of the physical right-block and partial-donor sources. This is one general family for every n≥2 (not a claim all dimensions). It reaches both actual adjacent critical ranks with noninteger r/b, not merely one side. No finite scans.

## 1. High dedicated-source gate can use a sparse set of monomial inputs

In both `AOP-2-ArbitraryFirstAxis-MixedDegree-PhysicalRightBlocks-TopOnlyFreedom-FullRankGate.md` and `AOP-2-PhysicalRightBlocks-ActualPartialDonor-And-GenericSpecialRowRealization.md`, replace the sufficient gate K≥e_H(d+1) by
    K≥e_H [1+ceil(d/n)].
Indeed in the true high-target literal diagonal proof the target map E_l:U0→Poly_d NEED NOT be surjective (high group has no own homogeneous source). It only needs to witness a full row-rank map after all actual donor polynomial multipliers of degree n−1. Choose the set of degrees T={0,n,2n,...,floor(d/n)n} plus d if not already present. Its size 1+ceil(d/n); successive gaps ≤n and last is d, so intervals [t,t+n−1], t∈T, cover every integer 0,...,d+n−1=a−3. Choose independent g_{l,t} for each high label l and t∈T, prescribe E_{l'}(g_{l,t})=z^t for l'=l, zero otherwise. Dedicate one true donor per desired monomial at l. Its own E kills the one designated g_{l,t} (possible D≥1, and donor not a special constrained selected group in partial case), and choose polynomial multiplier J near z^{e−t} with e−t∈[0,n−1]. Exact same selected-label count, simple distinct-root deformation, and full row-rank witness. That condition is an open in the full allowed E space, so the convenient sparse high E specialization need NOT be retained, and can meet all ordinary/special actual module rank opens exactly as before. No change to partial residual support or moment argument. This proves the weaker gate.

## 2. Family and exact critical ranks

Fix integers n≥2 and A≥n+1 with A≡1 mod n and A≥n(n−1). Put a=n+A, H₀=(A−1)/n, k₀=a−1. For all sufficiently large positive b satisfying
    b≡0 (mod n),   b+H₀+k₀≡0 (mod A),
define C₀=(b+H₀+k₀)/A and c=n C₀. These are infinitely many b since gcd(n,A)=1. Define
    r_−=bn+A−1,   r_+=bn+A.
Then generic true tangent ranks at these two integers equal the expected dimension, hence all ranks at (a,b,c). The two wide axes may be swapped to sort the dimensions. This is an eventual affine family (fixed n,A), no universal threshold or interpolation to all nearby formats.

At r_− take h=A−1=nH₀ and distribute extra high labels evenly, h_p=H₀ in n physical right blocks C_p=C₀. Every block has K_p=A C₀−(b+H₀)=k₀, d=A−2, D_p=k₀−(A−1)=n. The signed block room equals
    zK_p−r_p(a−2)−h w_p
      =b(K_p−(a−2))−h C₀−h_p(a−2)
      =C₀−k₀(H₀+1).
Thus the total room at r_− is Δ_−=n[C₀−k₀(H₀+1)]>0 for sufficiently large b, and Δ_−<nC₀=c<a+b+c−2. Therefore r_− is exactly the true floor of abc/(a+b+c−2), r_+ its ceiling, strictly nonperfect.

The sparse high input gate is valid for e_H≤2:
    e_H [1+ceil((A−2)/n)]≤2(H₀+1)≤n+A−1=k₀.
Indeed (A−2)/n=H₀−1/n, ceiling H₀, and k₀=n(H₀+1). This holds for all permitted A, not only A=n(n−1)+1.

## 3. Floor r_−: all blocks lower sign and whole low donors

Here z=b−A+1 is divisible by n, L=z(n−1)/n, D=n. Remaining high donors z−L=z/n. For each H choose a pool of size
    M_H≥max(A_H, ceil((w+A_H)/n)),  A_H=e_H(a−2),
ensuring ρ_H=n M_H−A_H≥w. As b grows, w=C₀−k₀ grows, so the ceiling bound dominates fixed A_H. The sum of required ceilings is at most (h w+Σ A_H+h(n−1))/n. Available donor count z/n exceeds this for large b because
    z−h w−Σ A_H = C₀−k₀(H₀+1) → ∞.
(The equality is the signed block room after exact low donor use.) Increase pool sizes arbitrarily to use exactly the available total. All L/D and reserve gates hold eventually: z grows, L≥n and n≤z−1; L≥w since its leading coefficient in b is (n−1)/n>1/A; C₀≥2k₀ and C₀≥max e_H(a−1) eventually. Thus the physical block lower theorem and sparse input gate prove actual full expected rank at r_−.

## 4. Ceiling r_+: one low-only block and remaining partial upper blocks

Now h=A, distribute the extra high label counts as H₀+1 in ONE block p*, H₀ in all other blocks, keeping C_p=C₀. In p* we have K'=k₀−1=a−2, D'=n−1. The low-only upper gate of the partial-donor addendum proves zero actual conormal there (z≥n for large b); no high diagonal rank or reserve required.

In each unchanged block K=k₀,D=n,w=C₀−k₀. z'=b−A≡−1 mod n, so the low assignment has
    F=floor(z'(n−1)/n), J=1, R=n−1, S=2.
The high pools use z'−F−1 full donors and one partial source. Choose any distinguished high H*. For upper residual ranks require
    A_H≤M_H≤floor((w+A_H−R·1_{H=H*})/n),
with lower bound A_H*+1 in distinguished pool for its one selected low target not dedicated. These intervals nonempty for large b (w grows, lower bounds fixed). Total lower bound eventually below full donor count. Total upper capacities at least donor count because their sum before floors exceeds it by
    [h w + Σ A_H − R − n(z'−F−1)]/n
      = [h w + Σ A_H − z']/n
      = k₀(H₀+1)/n .
Each of h=A floors loses at most (n−1)/n. Our A≥n(n−1) guarantees
    k₀(H₀+1)=(A+n−1)²/n≥A(n−1).
Thus integer capacities can be filled to exactly the available count (greedily increase from lower bounds). The signed block room here is −k₀(H₀+1), matching the calculation. All pool signs upper. Partial special conditions hold: D+R=2n−1≤k₀ since A≥n, F≥n and D+J≤z'−1 eventually; C₀≥k₀+(d+1)R+S, C₀≥S+D+1 and C₀≥S+max e_H(a−1), C₀≥2k₀ eventually. F≥w since (n−1)/n>1/A. Sparse high-input gate as §2. The actual partial upper theorem gives zero conormal in every unchanged block. All block upper rank opens intersect in common physical geometry (actual direct-sum decomposition holds for all choices), so r_+ is truly full.

Thus all ranks at these eventual affine formats follow from exact floor independence and ceiling fullness by ordinary subset/adding-mark monotonicity. The result uses only actual physical rank proof sources above, not H3 prior paper or individual cases. Whether family overlaps already accepted AOP coverage is a separate ledger question. In particular it cannot be used to claim arbitrary rational aspect closure.