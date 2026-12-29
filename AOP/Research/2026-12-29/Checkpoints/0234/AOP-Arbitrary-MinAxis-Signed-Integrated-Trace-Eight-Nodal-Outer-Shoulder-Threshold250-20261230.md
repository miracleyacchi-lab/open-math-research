# Integrated actual code trace at eight nodes: a≥250, b≥625a, the whole wide shoulder 2b≤c≤9b/4

30 December 2026 JST. New mathematical result for independent audit, no Lean. The target is independence at the true floor r=floor(abc/(L+c)), L=a+b−2, E=ab−r, Q=E/L, Δ=abc−r(L+c), at all stated formats. The key improvement is geometric rather than a smaller fixed enumeration: integrate the actual code span over first-projection dimension instead of discarding all components below one cutoff. For context, the pinned earlier true contact telescope and outer-radial construction are SHA256 75744bd64812a6df215b6e9dd9acfefdcaeda0fe37671bcf658007ca2857d5c4 and 40c8dec408cd8439c53b40a23eb5aade75e5d1cb50822933c133b88c23cfbba1; the actual LINEAR_NODAL is blob bb1a237c8e8953486b73cbf3d6b17b2ddfcff86dae. Their signed rank and full-spark assumptions are unchanged, except the exact number of genuinely identified nodes.

## 1. Eight-node physical slice rank

Use original LINEAR_NODAL with J=floor(r/(8c)) groups of eight distinct sample-external nodes, G=7J and N₁=a+G−1. Nodes are admissible as 8J≤a+G. The closed incidence has actual first-, second-, and third-arm annihilations, and preserves the upper bound z on the genuine general first-slice rank. Saturated factors M=UV of normal rank k and sum of column degrees e satisfy the original derivative division, occupy all genuine polynomial rank opens, and evaluate independently at all 8J specified nodes in both factors before nodal constraints. Indeed each degree and its complementary degree allowance is at least floor(r/c)≥8J. If at one node group the common product has rank k−ℓ, the exact codimension in 8 pairs of full-column U and arbitrary V is
  8ℓ(c−k+ℓ)+7(k−ℓ)(b+c−k+ℓ)
  =7k(b+c−k)+ℓ[(c−b)−6u]+ℓ²,     u=b−k.
For this formula choose one common rank-(k−ℓ) matrix, then at each node a k-plane containing its image and a basis of that k-plane; V is uniquely determined. This is the identical dimension proof of the preceding triple-node note, now for eight actual nodes. The cost is initially at least 7k(b+c−k)−5uk, because c−b≥b≥u and ℓ≤k. It reaches the full ≥7k(b+c−k) once we know u≤b/6.

From the genuine sample conditions at least 2k(r−N₁) codimension is imposed on the sample pair variables (rank losses are totaled by the one k-minor). The degree-preserving polynomial gauge still contributes at least k² free dimensions and the overall M scaling one more; the true signed identity ac−(b+c)r/b=(a−2)r/b+Δ/b is unchanged. First taking the weaker nodal cost gives
  (2J−1)u < (a−2)r/b+(c−b)(r/b−e/k)+2N₁+Δ/b,
  r/b−e/k≤min(1,u/k).
With L/b≤1.0016 and 2≤c/b≤2.25,
  .666a<r/b<.693a, .3075a<r/c, .3075a<Q<.334a,
  Δ/b<5, N₁<1.292a, 2J−1>.064875a, G−1>.2370625a.
These follow from exact floor within one, r/c>.3075a via 1/3.2516>.3075 (even subtracting 1/c), and J>.0384375a−1. The upper J uses r/c<a/3; r/b lower uses 2/3.0016. Therefore
  u/b < .693/(.064875·625)+1.25/(.064875·250)
           +(2.584+5/250)/(.064875·156250) < .095 .
The stronger group cost now holds since 6u<b. Reapply the same count with G−1 in place of 2J−1. Its sharpened effective coefficient G−1−(c−b)/k is >.2315a because k>.905b. Thus
  u/a<.693/.2315+2.584/(.2315·250)+5/(.2315·250²)<3.039.
We have k−z≤N₁k/r<2, so the old actual contact count gives m<a+u<4.04a. The exact telescope hypothesis m≤b−K+1 for K=ceil(E/(b−1))≤a, and its r−K≥a, hold. Hence H<(Q+L/(c−L))m<(Q+1.004)m, with σ=−Δ maintained in its actual inequality.

Take ρ=9m<36.36a; H+ρ<am. The genuine same outside code in the frozen signed source exists under a defect, with its upper bound on normalized total rank
  δ_actual < 1/9 + (1+1.004/9)/(.3075·250)
                        +(1+1.004/(.3075·250))4.04/625
               < .132119.
It derives from real moving radial relations and is not an upper bound on generic arbitrary code subspaces.

## 2. A stronger exact column inequality replacing the single-dimension cutoff

Perform the previous normalized isotropic compact limit and actual coordinate-column specialization. In every real column quotient, write q for its first dimension, X_i for the generic affine first vectors at outside nonowners, β_i for the isotropic code vectors, and D=span(X_i⊗β_i), d=dim D. The count N₀=r−a refers to all outside labels, including at most a column owners subsequently omitted. We have q∈(.3035a,.339a) and N₀>.665ab≥415.625a². The trace condition gives: any code subspace containing n code lines of the original isotropic list has dimension ≥ρ n/N₀. This statement is invariant under a simultaneous GL(ρ) change, although the individual norms need not be. Omission of at most a labels does not lose full code span, because N₀/ρ>a. The d basis products therefore already contain ρ independent code factors. Use GL(ρ) to normalize those code vectors projectively to the standard lines, without changing d, and condition on the d basis first vectors. The transformed projective code factors of the remaining basis products require at most (d−ρ)(ρ−1) additional transcendence parameters. Consequently the projective rank-one incidence X⊂P^(q−1)×P^(ρ−1) defined by membership in D and every irreducible component of it are defined over an algebraically closed extension of the conditioned field of at most that transcendence degree.

For every retained nonbasis label choose h_i equal to the maximal first-projection dimension of an incidence component containing its actual pair ([X_i],[β_i]). All these affine X_i have transcendence degree q each jointly over the conditioned field: the first vectors before choosing code or taking its normalized limit were independently algebraically general in this column. Even if the field defining D involves their coordinates through the code, its cost is precisely bounded as above. Over the enlarged field, each such X_i has transcendence degree ≤h_i+1. Therefore the **sum** of all first-coordinate deficits (not only the number over one cutoff) satisfies
  Σ_i(q−1−h_i) ≤ (d−ρ)(ρ−1).
Assign h_i=0 to the omitted owners and basis labels. In total
  Σ_i h_i ≥ (q−1)(N₀−d−a)−(d−ρ)(ρ−1).             (A)

Order the finitely many irreducible incidence components by descending first-projection dimension h_j. Let v_j be the dimension its second-code span adds to the spans of all preceding components. For any real threshold s>0 the code span from components having h_j≥s contains every β_i with h_i≥s, so has dimension ≥ρ·#{i:h_i≥s}/N₀ by the invariant trace. Integrate the two integer step functions:
  Σ_j h_j v_j ≥ (ρ/N₀)Σ_i h_i.                  (B)
This is the improved spectral-count step; it does not require independence of any limiting code subset.

## 3. Actual analytic germ step with uniform affine lex bound

At each component use the old normalized analytic coordinate ratios of its first projection and the genuine projected code germ coordinates, after quotienting by preceding code spans. A nonzero code contribution v_j yields v_j independent scalar germs and their products by the h_j independent first coordinate ratios. Quotienting rejects all earlier products, so these ranks add over the components. Pass to different initial monomials, group by unused exponents, homogenize, and take initial lex shadows using the same normalized lex theorem in OUTER_CODE. We prove that every such group of size v≤ρ at first dimension h grows by at least v(h/3−.016a). The following independent finite-size comparisons are uniform in a≥250 and do not run any generic rank.

For h≥.192a, thirteen first-variable blocks in the cubic lex ordering together have room because 13 binom(h−10,2)has lower bound 9139 at the limiting value h=48, exceeds 36.36a at a=250, and grows divided by a. In each of the first thirteen blocks strip one copy of its earliest variable. The remainder has degree two in n≥h+2−13 variables. Take its upper shadow only in those n variables, so the blocks remain disjoint by earliest index. A set of degree-ℓ monomials in n variables grows by ≥(n+ℓ)/(ℓ+1): weight the edge to x_i m by the exponent of x_i in its target, so every outgoing total is n+ℓ and any incoming total at most ℓ+1. Thus the cubic lex growth here is at least (h+4−13)/3=(h−9)/3≥h/3−.016a. A higher homogeneous degree does not change these cubic counts: the fixed common first-variable prefix factors out of the initial segment and its shadow, as in the original normalized lex argument.

At h<.192a write R=1+.016a. If h≤3R the trivial keeping of all v monomials suffices. At 3R≤h≤(21/4)R use degree six: capacity binom(h+6,6) exceeds ρ already at h=15,a=250 and its minimal lower bound divided by a increases. At (21/4)R≤h≤(15/2)R use degree four, capacity binom(h+4,4) similarly at h=26.25,a=250 and increasing relative to a. At (15/2)R≤h<.192a use degree three, capacity binom(h+3,3)>ρ at h=37.5,a=250 and increasing relative to a. For these increasing statements, each lower h endpoint is affine h₀=α a+β; derivative of the logarithm of its binomial product divided by a is positive since every factor contributes at least α/(α a+β+ℓ), and ℓ α a>α a+β+ℓ already at a=250. In each range pass to degree ℓ via the initial lex common first-variable prefix and use the weighted shadow (h+ℓ+1)/(ℓ+1). It is ≥h/3−.016a by the stated upper range bound; for ℓ=3 this uses h/12≤.016a. Grouping and reassembling the genuine analytic germs proves the uniform bound for every component, without requiring its first distribution to be generic or full.

## 4. Exact contradiction

Let δ=d/(qρ). By the component quotient rank additions, (B), and (A),
  d ≥ Σ_j (h_j/3−.016a)v_j
    ≥ (ρ/(3N₀))[(q−1)(N₀−d−a)−(d−ρ)(ρ−1)]−.016aρ.
In particular
  δ [3+(ρ²+qρ)/N₀]
    ≥ 1−(1+.048a)/q−a/N₀.
Using the explicit bounds above gives
  δ > [1−(.004+.048)/.3035−1/(415.625·250)] /
          [3+(36.36²+.339·36.36)/415.625]
       > .133427 .
Thus every genuine coordinate column has normalized rank >.133427. Sum with Σq=E and use the same compact normalized specialization conclusion of OUTER_CODE, contradicting δ_actual<.132119. This excludes real signed generic defect throughout the stated shoulder.

No true rank is calculated numerically and no earlier threshold is promoted by inference while this argument awaits independent review.
