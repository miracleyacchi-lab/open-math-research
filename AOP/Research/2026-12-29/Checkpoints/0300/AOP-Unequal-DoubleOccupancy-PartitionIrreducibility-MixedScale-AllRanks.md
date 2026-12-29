# Removing the raw p>B condition by actual low tangency; mixed fixed/scaled axes

30 December 2026 JST, mathematical extension for independent review. Uses the independently audited no-width double-occupancy theorem AOP-Unequal-NoWidth-DoubleOccupancy-AllRemainders-AllFixedAspectRays.md. This is a true generic rank result when the partition gates below hold, not a universal assertion that every partition is harmless.

## 1. Exact partition premise replacing p>B

Use the genuine mixed last-axis problem of the double-occupancy theorem: base m≥3, dimensions a_i≥2, N=product a_i, S=sum(a_i−1), p pure radial marks, A active tangent owners, d last dimension, A=kd+H, q=N−p=kS+σ with 1≤σ<S. Keep its actual base tangent independence, high-group occupancy and penultimate room gates. Instead of p>B=a_min+N/a_min−2, it suffices to assume the following for every nontrivial partition I|J of the base factors. Choose the ordering α=N_I≤β=N_J and set
  t=max(0,k−α+1), z=max(0,p−α+1).
Let τ_J(t) denote the actual generic affine tangent-span dimension of t pure owners in the genuine sub-Segre on factors J, with τ_J(0)=0. Require
  τ_J(t)+z−t ≥ β.                                      (P)

Proof: if a final nonzero low-cokernel form f were reducible, write f=g_I h_J, with nonzero actual multilinear factors in disjoint groups I,J. Full-spark projections of all p generic physical marks onto I imply at most α−1 of them have g=0. Thus at least z of the actual p mark labels have g≠0, and at least t of the specific k low active owners have g≠0. Choose exactly those many distinct labels, including the t low owners among the z. At all chosen labels, h=0 since f=0 and g≠0. For each chosen low owner, f annihilates its full actual affine base tangent (it annihilates pure radial plus reduced tangent); taking variation in any J-factor while keeping all I factors fixed gives g times the derivative of h, so h annihilates the entire actual J-subproduct affine tangent at that projected point. Projected generic physical marks onto J are genuinely generic in their J-subproduct; for every specified t and z-label subset, their tangent-plus-simple-span has generic dimension min(β,τ_J(t)+z−t). Indeed take t generic tangent marks first and add the z−t generic pure lines, increasing dimension by one until the ambient fills because true pure products span. All finite subset and partition opens meet on the actual p-mark parameter product. Hence (P) forces h=0 as polynomial, contradiction.

Therefore every final nonzero f in each actual low-cokernel space is irreducible. This is precisely the sole use of p>B in §2 of the double-occupancy theorem, and every subsequent fixed-f incidence and physical maximum-rank motion step is unchanged. In particular there is no need to count or control reducible forms on special f-sections; they simply cannot occur on the generic physical tuple under (P). The case z≥β covers the premise automatically. The prior simpler p>B implies (P) since then p≥α+β−1 for every partition, thus z≥β.

Useful proven numerical lower bounds for τ_J(t), usable in (P):
* Let A_J=max_{j∈J} a_j. Then τ_J(t)≥min(β,t A_J), by choosing t distinct actual pure products of coordinates in the other factors and using the full largest-axis tangent ruling in each selected independent slice. If t≥β/A_J choose all coordinate slices and append any new marks, giving full span. Rank openness gives generic lower bound. This also works for |J|=1 (one slice).
* Let S_J=sum_{j∈J}(a_j−1), b_J=S_J+1. Primary Blomenhofer–Casarotti arXiv:2312.12335v2, Corollary 3.5, https://arxiv.org/html/2312.12335v2 (lines 203–227, independently read): actual generic affine tangent independence at any integer r≤β/b_J−b_J, and full span at integer r≥β/b_J+b_J, for the Segre affine cone invariant in the irreducible tensor product module. Hence a safe lower bound is b_J min(t,max(0,floor(β/b_J−b_J))); replace it by β whenever t≥ceil(β/b_J+b_J). This is valid for all factor dimensions and can be combined with the coordinate ruling bound by maximum. Exact known subproduct rank results may improve these explicit lower bounds, but no unproved AOP input is presumed.

Testing (P) is finite in the given factor count, using only nontrivial partitions and actual rank bounds, not a sweep of tensor formats. For ordinary adjacent critical integers, testing (P) at the lower p,k suffices for upper also: both p and k weakly increase, hence z,t weakly increase, and actual generic mixed tangent-plus-pure span is nondecreasing (append a pure mark if z increases; at fixed z, replace one existing pure line by its full tangent if t increases). Formalize using common generic labels; no assumption that τ(t+1)−τ(t)≥1 after saturation is needed.

## 2. Every fixed-axis + at least four scaled-axis family

Fix any finite list of constant vector dimensions ≥2 (possibly empty). Also fix at least four positive integral aspect ratios. Scale the latter by integer n→∞, leaving the constant dimensions unchanged. Choose one scaled axis as last, d=w_d n; the remaining ℓ≥3 scaled axes have dimensions w_i n and all constant axes are in the base. Write C for product of constant base dims (1 if none), P for product of scaled base ratios, A_0 for sum of scaled base ratios, δ=w_d. Thus
  N=C P n^ℓ,   S=A_0 n+O(1),   d=δn.
For both adjacent critical integers r=p=A, 
  p=Nd/(S+d)+O(1), 
  k=floor(r/d)=N/(S+d)+O(1),
  p/N→δ/(A_0+δ),    k=Θ(n^{ℓ−1}).
Since ℓ≥3, k≫S. Actual base k+2 tangent independence follows directly from BC Corollary 3.5: the base affine cone has dimension S+1, and
  N/(S+1)−(k+2)=Θ(n^{ℓ−1})≫S+1,
because A_0/(A_0+δ)<1. Room N−(k+2)S−(2k+2)>0 eventually by the same leading constant (kS/N→A_0/(A_0+δ)<1). Thus all double-occupancy gates other than p>B hold eventually whenever σ in its needed range. If σ outside range, true k/k+1 basis grouping is sign compatible, as in that theorem.

Verify partition premise (P) for every partition:
* If both sides contain at least one scaled axis, α+β=o(N) (each side is product with at most ℓ−1 scaled axes, while N is order n^ℓ), so p≥α+β−1 eventually. Then z≥β.
* Otherwise order the sides with I consisting entirely of constant axes (α≥2 fixed) and J containing all ℓ scaled axes (and perhaps other constant axes). β=N/α and S_J=A_0 n+O(1). Put λ=δ/(A_0+δ). If λ>1/α, then p−α+1≥β eventually, pure coverage.
* If λ<1/α, then (α−1)δ<A_0. Here t=k−α+1 eventually, and 
    t/(β/(S_J+1))→α A_0/(A_0+δ)>α−1≥1.
  The inequality is strict even at α=2, by the strict assumption on λ. Thus t≥β/(S_J+1)+(S_J+1) eventually, since β/(S_J+1)=Θ(n^{ℓ−1})≫S_J+1. BC Corollary 3.5 gives τ_J(t)=β, so (P).
* If λ=1/α, then p=β+O(n^{ℓ−1}), since denominators differ only by constant lower terms from (A_0+δ)n and the rounding O(1). Thus z−t=β+O(n^{ℓ−1}), while the genuine coordinate largest-axis bound yields τ_J(t)≥min(β,t A_J)=Ω(n^ℓ), where t=Θ(n^{ℓ−1}) and A_J=Θ(n). Consequently τ_J(t)+z−t≥β for all sufficiently large n, of either rounding sign.

There are finitely many partitions of the fixed factor count, so all premises hold eventually simultaneously. By the audited double-occupancy rank theorem with this irreducibility replacement, both critical ranks are exact, hence all secants by subset and span extension. This proves every fixed-positive-aspect family in at least four scaled axes even after adjoining ANY finite list of fixed small extra factors. In particular examples (2,2,n,n,n,n), (2,3,2n,3n,5n,7n), and arbitrary many constant binary factors are covered eventually, with no fixed minimum-dimension growth required. This is an asymptotic exact-rank assertion, not approximate far rank, and no novelty/priority claim. It does not include families with only three or fewer scaled axes automatically. All proof inputs are algebraic actual tangents and the cited known BC far theorem.

## 3. Non-asymptotic arithmetic for arbitrary shapes

Let chosen last d≥3. Base m≥3, dimensions a_i≥2, N,S as above. Put
  X=N/(S+d),  G=N(d−1)/[(S+1)(S+d)], 
  p0=floor(dX), k0=floor(p0/d).
Assume X≥2S, G≥S+3+1/d, and either the simpler dX>B+1 or for every partition (P) at p0,k0 as in §1, using the explicit safe rank lower bound there. Then every secant rank is expected. This follows directly from the grouped theorem's checked ordinary arithmetic gate: both k≥2S, actual base k+2 independence by BC, exact initial room, sign-compatible outside σ interval. Inside σ interval, partition premise (P) verified for p0,k0 still holds at upper critical by monotonic actual mixed span. Thus this is a completely explicit dimension-based arithmetic gate for arbitrary shapes (finite factor partitions, exact rational computations, not format-rank sweeping).

A particularly clean sufficient condition, choose the largest axis as last:
  a_min≥m+2,  d≥max_i a_i,  N≥m(S+5)(S+d).
Indeed X≥m(S+5)≥2S. Since S≤m(d−1),
  G≥(S+5)S/(S+1)=S+4−4/(S+1)>S+3+1/d
as S≥m(m+1)≥12 and d≥5. Also dX≥N/(m+1), because S≤m d. For a_min≥m+2, 
  N/(m+1)−N/a_min ≥ N/[(m+1)(m+2)]>a_min,
using N≥a_min^m and (m+2)^{m−1}>(m+1)(m+2) for m≥3. Hence dX>B+1. All exact gates hold. This covers an explicit broad balanced-to-moderately-skew region, with arbitrary dimensions above this minimum (not fixed aspect only); equivalently the chosen largest d satisfies d≤N/[m(S+5)]−S. Regions with small k, very large d, or failing partition premises are not inferred.

## 4. Optional equal four improvement already from known 3D base lower rank

For (n,n,n,n), all n≥24, use direct grouped theorem gates instead of the BC sufficient G threshold. N=n³,S=3(n−1),d=n. X=n³/(4n−3)≥6(n−1)=2S since n³−24n²+42n−18>0 for n≥24. Thus either critical k≥2S. p>B by the preceding minimum argument (a_min=n≥5). The audited three-factor lower source AOP-FarRanks-Odd-ThreeFactor-Mixed-Block-Lower.md establishes actual base lower independent rank n floor(n²/(3n−2))≥n²/3−n for n≥3. Critical k+2≤n³/(4n−3)+2+1/n≤n²/4+n/4+2+1/n, and the former lower bound exceeds this for n≥24 (difference ≥n²/12−5n/4−2−1/n>0). Exact penultimate room from N−(k+2)S−(2k+2)≥n³(n−2)/(4n−3)−(3n−1)/n−6n+4>0 for n≥24, using lower n²(n−2)/4−6n+1. Hence grouped theorem or sign-compatible slice grouping proves both criticals, all secants for equal n≥24. This finite numerical threshold is an illustration; the principal new result is §1 and §2.
