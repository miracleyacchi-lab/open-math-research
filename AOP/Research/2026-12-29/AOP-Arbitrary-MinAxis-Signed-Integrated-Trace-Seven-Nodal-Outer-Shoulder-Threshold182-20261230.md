# A seven-node actual integrated-trace shoulder at a≥182, b≥775a

30 December 2026 JST. Exact signed lower rank theorem proposed for independent audit. Let 182≤a, b≥775a, 2b≤c≤12b/5, L=a+b−2, r=floor(abc/(L+c)), E=ab−r, Q=E/L, Δ=abc−r(L+c). The claim is true affine tangent independence at r. This uses the actual integrated-trace eight-node proof at a250, SHA256 8bb6548643b9cc3ced30a25c5ec199eb1705e4f20f5011c8beb4c925b7fe7d2d, with transmitted source citation correction SHA256 78cfd340c434ceb4bb9e240fb0e16e2eea815d84b4c90857bafc73388f3a477b. It is not a rerun or a numerical tensor proof. Two refinements are essential here: retain the exact normalized code parameter saving (d−ρ)(ρ−1) rather than dρ, and use a small transition of quartic lex blocks to retain the same affine lower bound at smaller first projection dimensions.

## 1. Actual polynomial groups and exact contact

Use J=floor(r/(7c)) genuine groups of seven nodes, G=6J, N₁=a+G−1. The literal original nodal construction still permits all independent evaluations at the 7J group points: 7J≤N₁+1, and all saturated degrees and complementary degrees are at least floor(r/c)≥7J. Use actual first-arm differentiation to get the saturation and total sample-rank loss from the nonzero minor, with k the normal rank, u=b−k, e its column degree sum. At one common product of rank k−ℓ, the seven-node codimension is
  6k(b+c−k)+ℓ[(c−b)−5u]+ℓ² .
This is the identical exact factorization fiber calculation of the eight-node proof: one common matrix, each U a containing k-plane and an actual basis, then V unique. The first crude cost is ≥6k(b+c−k)−4uk, because c−b≥b≥u; the full cost ≥6k(b+c−k) applies when u≤b/5. Every actual sample-pair incidence has codimension at least 2k(r−N₁), and degree-preserving basis gauge costs at least k² with an independent overall nonzero scaling, as before. The exact true-floor identity ac−(b+c)r/b=(a−2)r/b+Δ/b gives
  (2J−1)u < (a−2)r/b + (c−b)(r/b−e/k) + 2N₁+Δ/b
first, with r/b−e/k≤min(1,u/k); after the crude estimate use G−1 instead of 2J−1.

From L/b≤1+1/775, c/b∈[2,2.4], floor within one, and a≥182,
  .666a<r/b<.706a, r/c>.294a, .294a<Q<.334a, Δ/b<5,
  N₁<1.286a, 2J−1>.0675a, G−1>.21353a.
For r/c use 1/(3.4+1/775)>.294006, still strict after the one-mark error at b≥775a. The same reciprocal gives the continuous lower Q; upper Q<.334a comes from c≥2b and floor error. Lower r/b uses 2/(3+1/775)>.66638. Bounds on coefficients use J>.042a−1 and N₁<a+6a/21. Therefore
  u/b < .706/(.0675·775)+1.4/(.0675·182)+(2.572+5/182)/(.0675·775·182) < .128 .
Now 5u<b, gaining the full nodal cost. Since k>.872b, the actual coefficient G−1−(c−b)/k>.2046a. Hence
  u/a < .706/.2046+2.572/(.2046·182)+5/(.2046·182²) <3.521.
The original bound k−z≤N₁k/r<2 yields true m≤L−z<a+u<4.53a (actual mixed Hessian at a marked pair has rank 2z and its J_i is isotropic). Thus m≤b−K+1 and r−K≥a for K=ceil(E/(b−1))≤a. The signed exact telescope gives H<(Q+L/(c−L))m<(Q+1.004)m. Take ρ=9m<40.77a, so H+ρ<am. The genuine moving-radial outside-code upper normalized rank is smaller than
  δ_U(a)=1/9+4.53/775 + [1+1.004/9+1.004·4.53/775]/(.294a) .
The actual code normalization/compact coordinate specialization is the unchanged original outer-code test, not a general replacement of the normal family.

## 2. Uniform actual-shadow rank on the integrated projection

For each actual coordinate column of dimension q, q>.294a−1 and q<.34a by floor/ceiling of E/b. N₀=r−a>.665ab≥.665·775a². As N₀/ρ>a, omission of its column owners preserves full code span. The exact integrated-trace step of the eight-node proof applies: choosing d actual basis products, normalizing ρ independent basis code lines by GL (the trace subspace dimension constraint is GL-invariant), and conditioning on these actual generic basis first vectors gives a remaining code parameter budget (d−ρ)(ρ−1). For the maximal first-projection dimensions h_i of the actual incidence components containing each other actual point, with h_i=0 on omitted and basis, one obtains
  Σ h_i ≥ (q−1)(N₀−d−a)−(d−ρ)(ρ−1).
The genuine component filtration sorted by h has Σ_j h_j v_j ≥ (ρ/N₀)Σ_i h_i for its incremental second-code span sizes v_j, by integrating the threshold isotropic dimension bound.

To apply the same lower affine shadow h/3−.016a, let R=1+.016a and take each positive-size analytic monomial group of cardinal at most ρ. Use the same original normalized lex theorem and independent initial-monomial reduction.
* At h≤3R its unchanged v germs suffice. At 3R≤h≤21R/4 use degree six, and at 21R/4≤h≤15R/2 use degree four. Sufficient capacity binom(h+ℓ,ℓ)>40.77a holds at the smallest h in each range and a=182 (respectively h=11.736 and 20.538), and grows divided by a. Weighted shadow (h+ℓ+1)/(ℓ+1)≥h/3−.016a by the upper range endpoints.
* At 15R/2≤h≤9R use quartic initial lex, split by earliest variable into at most four blocks. Their capacity suffices from 4 binom(h,3)>40.77a at h=29.34,a=182 and monotonic after dividing by a. Remove that earliest variable in each block; apply a degree-three weighted shadow separately only in its allowed later-variable family including itself, retaining earliest index on restoration. Minimum growth factor (h+1)/4≥h/3−.016a because h≤9R≤3+.192a for a≥182.
* At 9R≤h≤12R use degree-three weighted shadow without splitting; capacity binom(h+3,3) suffices at h=35.208,a=182. At h≥12R use cubic initial lex split into at most twelve earliest-variable blocks: 12 binom(h−9,2)>40.77a at the minimum h=46.944,a=182 and increasingly. Removing one earliest variable lets each use degree-two shadow, factor ≥(h−8)/3≥h/3−.016a since .048a≥8. Higher degree homogenization preserves these initial lex patterns up to a common first-variable prefix.

Capacity monotonicity follows in each comparison by differentiating the log of the positive product of consecutive linear factors divided by a: if the minimal factor derivative is c and its offsets are at most C, then the sum of ℓ log derivatives is ≥ℓ c/(ca+C)>1/a already at a182 and thereafter. The numerical endpoint capacities are strict (all five listed lower capacities exceed 8410, versus 7420.14 at the comparison endpoint). This proves the lower actual component rank v_j(h_j/3−.016a) by the original analytic-germ and independent shadow products, including all low-projection components rather than declaring them zero.

## 3. Use the exact normalized code parameter saving

For δ=d/(qρ), summing the true filtered ranks yields
  3δ ≥ 1−(1+.048a)/q−a/N₀ − δ qρ/N₀
           − (δ−1/q)ρ(ρ−1)/N₀ .
Here keep the actual subtraction 1/q. This follows by expanding (d−ρ)(ρ−1) exactly in the deficit bound; the conservative replacement of (q−1)/q by 1 in the omitted-basis/owner loss is allowed.

If δ≤δ_U(a), then rearranging the inequality is impossible. A sufficient strict contradiction is
  3δ_U(a)+δ_U(a)·.34·40.77/(.665·775)
   +max(0,δ_U(a)−1/(.34a))·40.77²/(.665·775)
    < 1−(1+.048a)/(.294a−1)−1/(.665·775a).
The left decreases with a: δ_U constant + B/a, and B>1/.34, so even its difference δ_U−1/(.34a) decreases. The right increases with a. At a=182, the left is <.80967 and the right >.81456 by the exact displayed rational expressions. Thus every genuine column has normalized rank >δ_U(a), contradicting the strict actual total upper after summing Σq=E and applying the same compact outside-code specialization. This excludes the actual signed defect on the asserted broad strip, not a different-rank conclusion.
