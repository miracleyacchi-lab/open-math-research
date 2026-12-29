# True signed very-wide shoulder at first axis 400: physical triple nodes and degree-two lex subblocks

30 December 2026 JST. Mathematical proof for independent audit, not Lean. For a≥400, b≥2000a and 2b≤c≤53b/25, let L=a+b−2, r=floor(abc/(L+c)), E=ab−r, Q=E/L, Δ=abc−r(L+c). The claim is true independence of the r actual tangent spaces. This uses the prior independently audited signed exact-contact source (SHA256 75744bd64812a6df215b6e9dd9acfefdcaeda0fe37671bcf658007ca2857d5c4) and its original signed outer-code source 40c8dec408cd8439c53b40a23eb5aade75e5d1cb50822933c133b88c23cfbba1. The pinned original LINEAR_NODAL thin geometry blob is bb1a237c8e8953486b73cbf3d6b17b2ddfcff86dae and the original OUTER_CODE uses exactly the isotropic specialization and prescribed mixed polynomial-rank argument already consumed. The new steps are the bounded arithmetic, the literal three-node cost, and the final lex improvement.

## 1. Actual three-node rather than two-node rank loss

Assume a true defect at the stated floor, with the actual general tensor conormal from the prior signed proof, and denote its typical first-slice matrix rank by z. Use the original LINEAR_NODAL specialization with s=2, J=floor(r/(3c)), G=2J and N₁=a+G−1. Each of J disjoint triples of nodes has equal evaluated first factor in the degree≤N₁ polynomial space. There are 3J≤N₁+1 nodes because J≤a. The actual projective closedness argument gives a nonzero polynomial matrix M for generic independent pair marks in this specialization, all sample ranks bounded by z, satisfying the actual two marked annihilations and the first-arm derivative annihilation. The degree-N₁ minor gives k−z≤N₁k/r and total sample rank loss at most N₁k, where k is its normal rank.

Saturating the real polynomial column module as in LINEAR_NODAL gives M=UV of normal rank k, column degrees d_j, row degrees at most N₁−d_j, e=Σd_j, r/b−e/k≤min(1,(b−k)/k). Every U at a node has full rank. The inequalities d_j≥floor(r/b) and N₁−d_j≥floor(r/c) make evaluation of all 3J node values onto before imposing nodality, in each factor entry, by interpolation. No linear sample-arm conditions are presumed independent inside this nodal fiber; they are counted in the independent sample mark variables, with their actual rank loss.

For a common product of rank k−ℓ at one triple of nodes, its dimension is (k−ℓ)(b+c−k+ℓ). Over this fixed product, in each factor pair choose a k-plane containing its column image, a basis thereof, then V is unique. This costs k²+ℓ(b−k) free parameters per node. Thus the exact codimension in the three full-column U and arbitrary V node values is
  3ℓ(c−k+ℓ)+2(k−ℓ)(b+c−k+ℓ)
  =2k(b+c−k)+ℓ[(c−b)−(b−k)]+ℓ² ≥2k(b+c−k),
since c≥2b. Sum on the independent node triples. The sample-pair incidence codimension is at least 2k(r−N₁). Finally, the degree-preserving polynomial basis-change gauge has dimension at least k². Indeed an entry from degree d_i to column d_j has dimension max(0,1+d_j−d_i), diagonal contributes one per column, and each off-diagonal pair contributes at least two. Order by degree; invertibility is the nonempty open of invertible constant equal-degree diagonal blocks. The action is free by rational full rank and preserves the saturated factors, all evaluations and rank conditions. Nonzero scaling of M gives another independent fiber degree. The same exact signed count therefore gives, u=b−k,
  (G−1)u < (a−2)r/b + (c−b)(r/b−e/k) +2N₁+Δ/b.
Here the sign is exact from ac−(b+c)r/b=(a−2)r/b+Δ/b. This needs only the physical first-arm derivative annihilation already used by the rational division in the saturation argument.

From L/b≤1+1/2000, c/b∈[2,2.12], r within one below abc/(L+c), and b≥2000a≥800000, we have
  .666a<r/b<.68a, r/c>.3204a,
  .3204a<Q<.334a, Δ/b<5,
  J>.1068a−1, G−1>.2061a, N₁<1.223a.
For example 1/3.1205>.32046, 1/(3+1/2000)>.33327, r/b lower uses 2/(3+1/2000), and J≤a/9. We now obtain u/b<.0153: divide the displayed rank inequality by .2061ab, use c−b≤1.12b, r/b−e/k≤1 and a≥400, to get upper bound
  .68/(.2061·2000)+1.12/(.2061·400)+(2.446+5/400)/(.2061·800000)<.0153.
Hence (G−1)−(c−b)/k>.2061a−1.12/.9847>.2032a. The sharper ratio bound u/k then gives
  u/a < .68/.2032+2.446/(.2032·400)+5/(.2032·400²)<3.377.
Since N₁k/r<1.223/.666<2, the original true m inequality gives m<a+u<4.377a. This verifies m≤b−K+1 with K=ceil(E/(b−1))≤a, and r−K≥a, as needed for the genuine exact-contact subflag. The latter theorem now applies without a≥1000: all its §1 hypotheses hold, and it gives H<(Q+L/(c−L))m<(Q+1.002)m.

## 2. Actual outer code and exact rank margins

Take ρ=9m<39.5a. The true contact subspace H satisfies H+ρ<am, so the old actual MOVING_RADIAL outside-code construction applies with precisely this choice. Its physical upper bound, divided by ρE, is strictly below
  1/9+(1+1.002/9)/(.3204·400)+(1+1.002/(.3204·400))·4.38/2000 < .122.
Use the same actual code normalization and coordinate-column specialization from OUTER_CODE; no assumption that limiting codes are full spark. The outside owner count is N₀=r−a>.665ab≥1330a², and every real column quotient dimension q′ lies strictly between .317a and .337a. Indeed floor(E/b)≥E/b−1>.3204a−1 and ceil(E/b)≤E/b+1<.334a(1+1/2000)+1.

Suppose a specialized column rank d<.122q′ρ. In the original incidence between actual first vectors and isotropic code vectors call a component large if its first projection has dimension at least .64q′. As in the original proof, up to a owners and d basis indices may be omitted; the remaining small-component-only indices are at most dρ/(.36q′−1). Since q′>.317a≥126.8, this bounds the total exception count by
  a+.122 q′ρ+.347ρ²
  < (1/400+.122·.337·39.5+.347·39.5²)a²
  < 543.1a² < .409N₀ .
The isotropic trace therefore gives a combined second-code span of dimension >.591ρ on large components. Process these components in their original filtration. It remains to strengthen the lex growth per component slightly; the generic analytic coordinate argument of OUTER_CODE itself is unchanged.

## 3. Lex improvement at every large component

Let h≥.64q′ be its first-projection dimension; h>.20288a. After quotienting out earlier component code spaces, pass to true local scalar germs and their h coordinate products, pull their distinct initial monomials, and group by the unused exponents, exactly as in OUTER_CODE. Homogenize in h+1 variables at degree ≥3. Each group size is at most ρ and can be bounded by its initial lex segment using the same normalized lex shadow theorem; the relevant degree-three lex capacity is sufficient because
  6 binom(h−3,2) > 39.5a ≥ ρ.
In fact substituting h>.20288a makes this strict at a=400, and the left lower bound divided by a is increasing thereafter (differentiate 3[(.20288a−3)(.20288a−4)]/a). The initial segment at the chosen common degree therefore has the same shadow as a degree-three initial segment up to a common power of the first variable.

Split that cubic segment by the earliest variable with positive exponent. There are at most six such blocks: each of the first six full blocks contains at least binom(h−3,2) cubics. For block j≤6 remove one copy of its first variable; the remaining monomials have degree two in h+2−j variables. Take their shadow only in those variables, so shadows from different blocks keep distinct earliest variable and are disjoint. In n variables any degree-two set grows under upper shadow by at least (n+2)/3: put on edge m→x_i m the exponent of x_i in its target. Outgoing weight at every source is n+2, whereas incoming weight at any target is at most three. Thus each block grows by at least (h+4−j)/3≥(h−2)/3. This proof avoids assuming the entire degree-two capacity at h≈81.

Consequently the actual column rank per dimension of second-code span gained is ≥(h−2)/3. Summing over large components and using q′>126.8 gives
  d/(q′ρ) > .591 (.64−2/126.8)/3 > .122,
contradiction. The true lower rank in the outer-code test holds in every actual coordinate column and survives the same compact normalized specialization. It contradicts the upper bound from §2. Hence the original actual rank r is independent.

All finite decimals used here represent exact rational numbers. No numerical rank computation, same-threshold rerun, nonphysical tangent directions, or changes to old ceiling sources occur.
