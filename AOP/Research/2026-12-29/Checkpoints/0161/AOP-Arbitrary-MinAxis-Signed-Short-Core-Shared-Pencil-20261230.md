# Short-core shared pencils and signed low-offset charged rank

30 December 2026 JST. New general physical geometry; independent audit requested, no Lean. It weakens the b0≥2d hypothesis of the actual shared-projection construction when the f-normal codimension is small. It gives a true critical-floor result on higher-end families not accessible via the old all-d row constraints.

Sources (fixed, actual geometry): TWO_FREE_OFFSETS blob 5e9bbf2a5f5d6b1b8908ecf41bcf6b556f217201, SHARED_SPINE blob f934e87079c168fb13b3514c724f742c8258a7ec at bc1d81d8fc7d682cf829aa767a37f898dbeffad2 (both Friedland/Workstreams/RECT-H3/2026-12-16/small-axis-and-width-free-reductions), FULL_MULTIBATCH blob 1427e931bc762b9336cccd423a49d2ba8b7e34e0 (inclusive-boundary-and-narrower-box), and signed contact AOP-Arbitrary-MinAxis-Signed-Charged-High-Floor-b24a-20261230.md §1, whose geometric inequality is conditional on actual full-normal dominance and the stated proper-support conditions, not intrinsically on b≥24a.

## 1. Literal geometry lemma

Let a≥3, d=(a−2)+f with integer f≥1, b=b0+k, E=b+d, and r=ab−E. Use a−2 principal rows p_g plus one inclusion row 0 and one companion row 2. Give the principal rows batches of at most T marked labels each, with total k≥1 (empty batches allowed). Assume
  b0≥d+Tf+1.
Then the k full f-dimensional annihilator spaces of projected actual AB tangents in the E-dimensional quotient can have a jointly generic prescribed tuple. The quotient kernel has an independent basis of exactly r genuine rank-one products that includes the k designated marks. No arbitrary derivative row is substituted. The claim concerns arbitrary f and rank parameters satisfying these displayed integer constraints, not only the low-offset numerical application below.

### Core with length-one blocks allowed

Write V0=Y0⊕D, dim Y0=b0, dim D=d. F0 includes Y0. Fix P:Y0→D onto. Use the balanced rectangular shift orbit in the common-P fibre for each principal row F_p=(A_g,P). The initial block lengths h_l are positive and differ by at most one. The usual open-orbit dimension computation applies already with length one: on source and target blocks of lengths h,h' a homomorphism is determined by its first domain column, of dimension max(0,h'−h+1). The target group preserving Y0 has dimension b0²+b0d+d²; the stabilizer is the invertible open of these commuting endomorphisms, with dimension d² by balance. Thus the orbit is open, and meets each onto-P fibre because changing the domain positions the surjection; its intersection in that affine fibre is dense. For the first principal row choose the actual blockwise companion with η_h=1 on every block. This is FULL_MULTIBATCH §2's physical companion and radial basis, also when a block has h=1 (the adjacent list is then empty). The companion shares P after the same common changes and yields 2b0−d actual core kernel products together with the first principal and F0 rows. For every later principal use the separate nonempty open of simple spectrum A_g−A_1 and its b0 genuine eigenvector radials (SHARED_SPINE §1). The total dimension is exactly (a−1)b0−d, and all core products are independent.

At a fixed scalar λ_i in principal batch g put H_i=Ann((F_p_g−λ_iF0)Y0), dimension d, with restriction C_i⊂Y0* injective. In the balanced shift chart these restriction rows are (1,λ_i,…,λ_i^(h_l−1)) on each block. Modulo row P the last coordinate of every block is deleted, so for u distinct parameters their joint projected span dimension is
  Σ_l min(u,h_l−1) = min(ud,b0−d).
Thus at most T selected f-planes can have jointly independent hats even modulo row P, by the linear independent-representatives lemma with f copies per parameter and b0−d≥Tf+1. Each individual C_i has image dimension at least f+1 modulo row P: min(d,b0−d)≥f+1. These are the only respective independence and complement requirements; we need neither all d rows nor C_i disjoint from row P.

For given generic desired core restrictions Kbar_i to V0, give them arbitrary graph lifts relative to their generic hats. At fixed P, the equations ζA_g=λ_iζ−θP for (ζ,θ)∈Kbar_i form an affine bundle over the direct-hat tuple, as in TWO_FREE_OFFSETS. Its balanced-shift open is nonempty by the preceding witnesses (and also dominates the balanced A_g open because the restriction witnesses exist there). The independent principal variables and their eigenvector opens therefore give the exact same tuple dominance over fixed P. The stronger hat independence modulo row P can be imposed as a common rank open. For a fixed own H_j, an opposite batch's hats remain independently generic; C_j⊕(⊕ hats K_i over that batch) is direct because d+Tf≤b0. This is a common finite intersection of nonempty opens, not a requirement of a generic relation between a batch and itself. The companion construction uses first core parameters only.

### Actual free scalar offsets without all-d companion control

Extend V=V0⊕<s_1,…,s_k> and choose genuine new B-basis vectors y_j. Let desired K_i⊂V* have the above restrictions with arbitrary scalar graph lifts. For j in batch h, solve for z_j∈Y0 such that all desired K_i in batch h kill s_j+z_j (at most Tf independent hats). Put
  F0 y_j=s_j+z_j,   F_p_h y_j=λ_j(s_j+z_j).
This supplies the actual own radial product. Select companion μ_2 generically, avoiding all λ_i. On ker P the maps φ((F_2−μ_2F0)w), φ∈H_j, have rank at least f+1, and on Kbar_j rank f: the leading μ_2 coefficient is restriction to ker P, already proved with projected C_j modulo row P. Therefore some w∈ker P kills every Kbar_j evaluation and gives a nonzero functional g_2 on H_j. Set
  F_2 y_j=μ_2(s_j+z_j)+(F_2−μ_2F0)w .
The last summand is (u_2,0) since Pw=0. This supplies an actual companion radial; unlike the old proof we choose this one g_2, not prescribe all d arbitrary evaluations. Complete g_2 to a basis of Kbar_j^⊥ in H_j^* with g_l indexed by the a−3 other principal rows. This is possible since dim H_j−f=a−2.

For each opposing principal l=p_g choose μ_l avoiding the needed finite exceptional set and set F_l y_j=μ_l(s_j+z_j)+(u_l,0). Choose u_l∈Y0 solving the prescribed evaluations g_l on H_j and the equations
  ψbar(u_l,0)=(λ_i−μ_l)(ψ(s_j)+ψbar(z_j))
for each ψ∈K_i in batch g. These are independent scalar equations by the own H_j plus opposite hats directness, so all right sides are attainable. For an empty batch just use the first evaluations. There are no residual simultaneous comparisons. Moreover the actual pencil difference F_l−F_2−(μ_l−μ_2)F0 has pure Y0 values on both core (A_g−B−(μ_l−μ_2)I) and y_j (u_l−u_2). Choose μ_l so the former map is invertible, and solve w_l∈Y0 with value u_l−u_2. This yields the true product
  (e_l−e_2−(μ_l−μ_2)e_0)⊗(y_j−w_l)
in the kernel. Together with the companion and own products these a−1 new radials have independent leading first-row pivots at scalar label j, and across j. Surjectivity is unchanged with each new independent s_j, so they complete the radial kernel of dimension r exactly.

At a designated mark i in batch g, annihilating its genuine second arm forces restriction to H_i and determines each scalar lift by its pencil: same-batch labels other than i require vanishing on s_j+z_j; the own scalar is also killed there by the F0 first-row arm. Outside the batch the nonzero μ_g−λ_i coefficient determines the scalar lift uniquely. At own scalar i the remaining first-arm rows give precisely the independent g_l basis including the chosen companion, so the core restriction is Kbar_i. Every prescribed K_i satisfies all these conditions by construction, and conversely they force exactly K_i. Hence the physical quotient tangents have dimension E−f=L and the full-normal tuple dominates, as claimed.

## 2. Mathematical true-floor application

Assume a≥100000, a≤b<24a, L=a+b−2, L<c<(a−1)(b−1), r=floor(abc/(L+c)), E=ab−r=L+f, integer 2≤f<250, and an actual defect. Put Q=E/L=1+u, u=f/L, α=1−L/c. In this regime x=E/b≤2.003, c/L≥a/x−1>a/3, so α>1−3/a, c>E,L, E<ab/2, r>E, r−1≥c, and r−1≤(a−1)(b−1). The last two follow exactly as in the earlier signed charged note from strict balance and f>0. The signed proper-support/contact inequality, when the new lemma supplies k actual dominant full f-normal planes, requires
  ku < max(Qu+1/α,Q²).                                           (C)
This is the identical true signed inequality under the restored geometry. No predetermined ceiling assertion is used.

For b>4a, use T=25 and b0=d+25f+1=a+26f−1. Then k=b−a−26f+1>0 and k<23a<25(a−2), so distribute the k labels in the allowed batches. Since u<.001251, the right side of (C) is <1.003. But
  ku= f(b−a−26f+1)/L ≥ f·(3/5)·(1−6500/(3a)) >1.17,
a contradiction. For a≤b≤4a use T=3 and b0=d+3f+1=a+4f−1. Then k=b−a−4f+1, and whenever it is positive k≤3(a−2) because f≥2. Floor arithmetic gives U=L/(c−L)≤x/(a−2x) and therefore
  L/α=L+L U,    with L U = L²/(c−L) ≤ Lx/(a−2x) < 8.
The equality uses α=(c−L)/c, and the last bound uses L²/(ab)≤b/a+2+a/b≤7, x=QL/b and a≥100000. Also f²/L<1. Hence L times the right side of (C) is strictly less than L+2f+8. It follows that the true floor is nondefective whenever
  (f−1)b ≥ (f+1)a+4f²+f+6,
which gives kf≥L+2f+8 and k>0. Combining both cases, **b≥3a+24** suffices over the whole low-f range 2≤f<250 at a≥100000; for f=2 this is exact substitution and for f≥3 the remaining (2f−4)a margin already dominates 4f²+f+6. For example f=3 needs b≥2a+23 by this same short-core gate. Together with the separately proved f1 and previous higher-f FOLDED gates, the only low-aspect high-end candidates now satisfy b<3a+24, 2≤f<10L/a (<41), and fail the displayed exact aspect-offset gate. These are not declared defective; the integer gate is merely a sufficient condition derived from the actual shared physical geometry.
