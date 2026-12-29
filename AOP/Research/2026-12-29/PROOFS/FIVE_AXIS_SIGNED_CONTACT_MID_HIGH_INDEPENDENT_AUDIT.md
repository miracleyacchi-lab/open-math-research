# Independent audit: signed five-axis mid-high floor (a=5,b≥150,3b/2<E≤2b)

Verdict: mathematical PASS on the adapted proof relative to its cited source lemmas. No Lean verification. Read-only Git source audit; no old H3 Lean execution, official root modification, or claim about other strips.

Original Git files read and blob IDs confirmed:
- SMALL_SEAM.md ea73d7fc8c62b086f4cabd6c9e07d4f56f64ba1a; SHARED_CORE_SEAM.md 97ed58523c7b3361e4a38eb4ff8ee11fccacb289
- FOLDED_CROSSES.md ddf7dd0bc0b206ca2cd3a5d507b225d5e8c0bcba
- LIFTS.md aea23f39e3ed8129a6999582df92b0e5ab9a6f14; CONTACT_FLAG.md be82f9a04a2e984fa8fb8f01ec59685d0fbcef95
- LINEAR_NODAL.md bb1a237c8e8953486b73cbf3d6b17b2ddfcff86d; ASYMMETRIC_NODAL.md 7f699f68de440ea7293004771bb0a24714bdec69; LINEAR_OUTER.md d05388056535f1fd89a32269ff44f273d74a1cd2
- HIGHER_RANK.md 4253d426058ede1f9f8f37cc5ad66753dee56da5; SECOND_ORDER.md fbb1158b422983ab1438d464799b0939506420ec; uniform-high-rank-contact/PROOF.md 5d0a8fe4574c7d449a8cd71b9898666892559eee; CONTACT_REFINEMENTS.md c8dd8e3d1f0d482fab253bf9bdd0e76808cc32a8; MIXED_RADICAL.md 26f8473041ba1a60be6065ed57146d9a0a4ec891.

## Floor contact, sign, and actual support charge
At floor r, σ=r(L+c)−abc≤0 and ν=abc−rank. The **true dependence** t'=ν+σ=r(L+c)−rank>0 is precisely the left nullity used in LIFTS, not ν by itself. From rm=t'+... get m>0. In these ranges r=5b−E≥3b, r>E, r−1≤(a−1)(b−1) since r<3.5b, and c/b<2.404 implies r−1≥c. E≤2b<ab/2. Full spark/symmetry, actual pair radial quotient and generic movement need no sign of σ; true dependence supplies the nonzero left relation that original ceiling paper obtained from σ≥0. Common radical and mixed radical at full support require c−w>1, immediate from c>L and w<L(m>0). Third-projection directness uses ceiling upper bound on row/column multiplicities; decreasing r to floor only weakens the upper requirement. No use of the later σ≥0 hypothesis in the contact rank-number consequences.

FOLDED_CROSSES §4 exact equations retain (c−w)H≤(r−w)m−ν−σ and (c−w)g≥(r−E−D)w+(r−w)j+ν. With D=c−L, Q=E/L,
 r−E−D=(Q−1)D+σ/L.
Since 0<w/L<1 and σ≤0, ν+σw/L≥ν+σ≥1. Hence strict lower movement holds. The exact fixed-pair derivative lower rank HIGHER_RANK is ν+hp−rs=ν+rw−cp. Subtracting at most p(p_Z−p) choices of P in Z leaves ≥ν+rw−cp_Z (p=c or p=p_Z). Substitute r=cQ+σ/L again to obtain ≥1+cQw−cp_Z. This justifies max(0,1+cQw−cp_Z), with no r≥cQ assumption at floor.

The joint record normalization of SMALL_SEAM/SHARED_CORE_SEAM uses r=ab−E and independent projected pair products; no r ceiling sign is used in the scalar reserve. Here a=5,p=k=a,t=10,d=E−b>b/2≥75,d0=d−a≥70, M=a(a−3)=10,d0≤b0=b−a. All source bounds hold. Two actual K_i intersect trivially because r−2≥3b−2>3(b−2) projected quotient dimension. Thus each cross cell costs 2g independent tests. Genuine normalized charge (not separate artificial arms) follows.

Independent tiny modular replay of the already-cited fixed scalar template: PRNG exactly 48271 mod2147483647, residues mod1009, a=5 and M=10 extras. Kernel rank15; five augmented ranks23 with free pairs (22,23),(22,23),(21,23),(21,22),(16,17); combined normalized null pivots 1,2,3,4,5,7,8,9,10,11; all x_{j1}, μ_j nonzero. All PASS. This is only the source paper's constant auxiliary mathematical certificate, not a new H3 computational verification.

## Nodal count
r/b∈[3,3.5), s=3, t=a−1−s=1, N=7 and F=1−δ, δ>1/2. Also c/b<2.404<s, r>c, so relevant degree bounds N−d_i≥floor(r/c)≥1. A true floor defect gives nonzero conormal; for the actual general kernel bundle all marked first-axis slice upper ranks ≤w (evaluation on second velocities only). Projectivized conormal incidence with this upper bound is closed proper dominant, yielding the same upper rank condition at nodal specialization without retaining any lower bound. LINEAR_NODAL saturation and sample conditions apply unchanged. ASYMMETRIC_NODAL §1 retains r/b+r/c−a sign exactly via ac−2r−(c−b)r/b=(a−2)r/b−σ/b. After division revised C_floor=((a−2)r/b+N)/b−σ/b². LINEAR_OUTER's single N cost is valid because maximal minor is product of the two factor minors and its total vanishing order controls the sum of rank losses. Both degree cap=1 and inequality (7) in SMALL_SEAM remain valid.

## Numerical/sign audit
Write θ=real rank−floor∈[0,1), E=5bL/(L+c)+θ. Then γ=c/L≥1.5, β=c/b−1<1.396 (using L/b≤1.02 and E/b−θ/b>1.5−1/150); weaker β<1.404 sufficient. Therefore βδ>.25. Also −σ<L+c, C_floor b<17.5+3.5=21 and C_floor<.14<.25. h−β>.596. Relaxed score gives b−k'<21/.298<71. Normal-rank loss k'−w≤7 k'/r<3, so w>b−74 and x=w/L>(150−74)/153>.49. u=Q−1>.47058 (weaker .456 bound valid), u<1. γ≤5/Q−1 follows E/b−θ/b=Q+(3Q−θ)/b>Q. Thus Q²/u<5; if y≥u uncharged bound already contradictory; charge positive at equality too.

For y<u, normalized charge is positive, derive a<B exactly. If 1+y>γ then .5<y<1 and α=1−1/γ≥1/3 imply B<1+1/y+3y<5 (convex open interval, endpoints 4.5 and 5). Else 1+y≤γ, decreasing x to x₀=.30 increases B; B decreases in y since Q−γu≥2√10−6>.30. Substitute its strict movement lower y, obtain (8). It decreases in γ, and γ≥5/(1.04+1.03u)−1 as in source. The two positive-partial-fraction and reciprocal coefficients in source convexity proof are valid (first numerator 3.648−1.339u, denom u(2.92−2.06u); second residual positive at denominator root). Independently computed exact endpoints with Python Fraction:
- u=57/125, bound 40296894653/8245651900=4.88704776065...
- u=1, bound 9837021/1985740=4.95383131729...
both strictly <4.96. Thus all ranges of y ruled out with correct signed charge.

No material flaw found in the adaptation. Dependence on paper-level original lemmas is preserved, not reclassified as Lean verification. The true floor theorem for this exact strip is supported.