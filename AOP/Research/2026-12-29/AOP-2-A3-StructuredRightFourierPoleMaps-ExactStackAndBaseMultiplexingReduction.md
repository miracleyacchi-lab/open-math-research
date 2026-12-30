# Structured right Fourier extra-pole maps: exact stacked rank and base-channel factorization

30 December 2026 JST. Structural reduction after `AOP-2-A3-GlobalPureChannels-PrivateSourcePoles-MatroidLiteralKernel-LeftFreedom.md`. Its genuinely independent left A_l channels are retained; this lemma simplifies their TRUE right matrices without assuming generic independent right maps. No combined literal or full critical result alone.

Use R long chains, s short chains, order the long chains each followed by one segment of short chains, with counts s_j (j=0,...,R−1) balanced (difference≤1), Σs_j=s. Short duration D0=(L−1)N+1, long duration D1=(L−1)(N+1)+1. Let e_j long start; segment j short starts e_j+D1+D0 a, a=0,...,s_j−1. Total circle length r exactly previous. Actual right pole response R_ξ is R×s matrix
    (R_ξ)_{ℓ,(j,a)}
       = ξ^{e_ℓ−(e_j+D1+D0 a)+ε_{ℓ,j}r},
    ε_{ℓ,j}=1 if j≥ℓ, else0
because segment j follows long ℓ precisely in that case, with chosen linear order starting long0. Extra poles ξ distinct off all physical r-th roots and0, so κ=ξ^r≠1,κ≠0.

Define for each short segment polynomial F_j(Y)=Σ_{a=0}^{s_j−1} u_{j,a} Y^a (zero if empty), evaluation coordinate ev_ξ,j=F_j(ξ^{-D0}). Then EXACT
    R_ξ u = diag(ξ^{e_ℓ}) · T(κ) · diag(ξ^{−e_j−D1}) · ev_ξ,
where T(κ)_{ℓ,j}=κ if j≥ℓ, else1. T invertible: consecutive row ℓ minus row ℓ+1 is (κ−1)e_ℓ, for ℓ=0,...,R−2, and remaining last row has final entry κ≠0. All factors valid distinct off roots. Thus for each extra pole, output row basis change reduces to independent scalar evaluation per segment. Across different ξ output changes are DIFFERENT, not a common simultaneous basis.

For q extra poles ξ_l with pairwise distinct inverse powers ξ_l^{-D0}, the STACKED right map u↦(R_{ξ_l}u)_l has exact rank
    Σ_j min(q,s_j)
because invert each output factor separately, and each segment polynomial evaluated at q distinct points is ordinary Vandermonde. Generic distinct poles meet inverse-power distinctness. This remains true if empty segments. In particular for q≤min s_j it is onto qR rows, and its kernel exactly all F_j divisible by common degree-q polynomial ∏_{l=1}^q(Y−ξ_l^{-D0}), leaving independent coefficient spaces of lengths s_j−q.

Now in the actual pure LEFT arbitrary-channel situation, abstract bulk operator Σ_{l=1}^p A_l⊗R_{ξ_l}: C^m⊗C^s→C^H⊗C^R, H=h−m, before literal restrictions. If integers k≤p,k≤min s_j, km≤H, choose first k A_l inclusions into mutually disjoint m-dimensional left output blocks; choose all remaining A_l to have image in complementary H−km space. These first k output blocks together have exact rank kmR by stacked right calculation. Their kernel is C^m tensored with common polynomial factor kernel, leaving balanced segment lengths s_j−k. On remaining poles (distinct inverse powers) each right restriction equals the SAME true mixing expression on lower-degree quotient polynomials multiplied by the nonzero common scalar ∏_{l≤k}(ξ^{-D0}−ξ_l^{-D0}). This scalar absorbed into that pole's arbitrary A_l. Thus remaining rank problem is reduced exactly to left pair m,H−km and right per-segment balanced lengths s_j−k (total s−kR), with same ξ-dependent T/diag output mixing.

For k=floor(s/R)−1≥0 when H≈m s/R, residual segment lengths1 or2, left ratio H'/m≈[1,2); for k=floor(s/R), residual lengths0 or1 and reciprocal sorted residual ratios. This suggests using the exact low-rank shift/third reservoir width-three witness, but the right maps are restricted T(ξ^r) and diag exponents, NOT arbitrary pencil blocks. In particular one cannot simultaneously remove their different ξ output basis changes and still regard A_l as free common left matrices. Also the baseline full literal diagonal subspace restricts this bulk kernel; base output elimination above proved on the FULL W-kernel only. Final maximum actual rank requires handling that restriction and structured residual, not just counting bulk capacities. No complete a3 rank theorem from this reduction.