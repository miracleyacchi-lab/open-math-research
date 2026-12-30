# Hybrid radix/binomial bank improvement: actual interior gate d² / log b → ∞

Immutable arithmetic/growth addendum to `AOP-LoneBinary-MaterialSkew-Interior-HybridHighRadix-BinaryBanks-LogDGate.md`. Independent audit pending as for that source; physical construction unchanged. New theorem candidate replaces its d log d/log b→∞ by the weaker d²/log b→∞ (equivalently d/√log b→∞). All other actual material-skew, true adjacent, and interior κ,σ=Θ(b) hypotheses retained.

The radix R in source is NOT a physical A-axis count. Only the number of multiplexed plane groups, not the number of digit types or colors, costs actual A planes or actual pair owners. Hence choose
    R = floor(exp(sqrt(log S)))
where log is natural and S=d+b−1∼b. For sufficiently large S, R→∞, log R∼√log S, R⁴≤S (4√log S≤log S eventually). Let n be the largest integer with R^n≤S; then n=Θ(√log S), n≥4, and B0=R^(n−2). Every actual edge t≤S still has exact t=B0 u+v, u<R³, v<B0. The lower-digit radix levels l=0..n−3 and top binary weights 2^i B0 (O(log R) levels) are the same exact decomposition as main source.

Check all costs without relying on R≤d:

1. The piece graph for each high slot s, lower radix level l, and digit j has exactly the same fixed degree caps, and at each slot/level each high has at most ONE piece across ALL digits. Fixed traffic cap T=floor(ε b), fixed palette bound P0 per digit/type apply independent of R. Total traffic in a slot/level summed across all its digit types is≤H=O(b), regardless of how many actual digit colors exist. Multiplexing those colors greedily by traffic≤2T has ≤1+H/T=O(1) A plane groups per slot/level. Hence O(n), not O(nR), actual A plane groups. In each a high selects at most one true color and its 2 pair owners.

2. The globally disjoint low-digit B pool sum over even ALL possible digit types/color palette entries is exactly bounded by
    D P0 Σ_{l=0}^{n−3}Σ_{j=1}^{R−1} jR^l
      = D P0 R(R^(n−2)−1)/2
      ≤ D P0 S/(2R)=o(b).
Discarding unused colors can only reduce it. This remains true even if R is much greater than d. Thus all actual low-digit common labels number o(b); the high eligibility H−W_G≥H−2T=Θ(b) and each group's 2P_G=o(b) hold. A high owns at most ONE common label per group and chooses at most ONE color per group. Its owned B coordinates distinct globally and none in selected plane pool; per-high owned/selected marks O(n), not O(R). Different generic invertible v_C's within one physical plane impose only finitely many simultaneous actual nonempty rank-open conditions for that literal format, no dimension lower bound by count of colors. Local cross-color complement lemma works for arbitrarily many distinct v_C in a fixed 4D plane by finite common opens.

3. Top quotient u<R³ has O(log R) binary bits. Graph degrees unchanged; constant m types and capped palette P1 per bit, constant piece subdivision t0 give O(log R) actual distinct high-digit planes and at most that many selected pair or owned low labels per original group. Actual top weight sum over possible bits <2S, so its B pool bound ≤(2P1/t0)S+O(log R)≤b/4, disjoint from o(b) low-digit pool. All high B axes use outside both at rank witnesses, with previous same-high forced B exclusions O(n+log R), irrespective of radix alphabet.

4. Total actual active A axes, per-owner selected pairs and common owned labels, and same-high previous forced B exclusions are O(n+log R)=O(√log S)=o(d) under d²/log b→∞. This fits h,k=Θ(d), d−h=Θ(d), and is o(b) as required. All forced per-plane high traffic caps stay O(εb), all actual incoming B cells remain distinct by color, and all global high/low rank and fixed physical transfer support cases of main source literally unchanged. The ordinary owner marks remain actual unrestricted pure products.

Thus the main exact hybrid proof runs with the displayed R and the weaker gate. No inference for d=O(√log b), tiny endpoints, or arbitrary unbalanced/noncomparable modes. The choice balances logarithmic number n of lower levels with logarithmic top binary range.