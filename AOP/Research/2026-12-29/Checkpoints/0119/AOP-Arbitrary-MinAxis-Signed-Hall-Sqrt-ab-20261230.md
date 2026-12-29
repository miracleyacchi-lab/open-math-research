# Wider signed Hall early band: a≥88 and t≤√(ab)

30 December 2026 JST. Symbolic arithmetic extension of the independently audited signed geometric Hall test in AOP-Arbitrary-MinAxis-Signed-Hall-Early-Long-Third-20261230.md. Secondary audit requested for this extension. No Lean, no finite seeds or sweep. Let 88≤a≤b, L=a+b−2, 10≤t=c−L≤√(ab), and r=floor(abc/(L+c)). The true affine tangent rank is r(L+c). In particular, together with the already audited arbitrary-min-axis signed MIX/REP theorem, this gives every 88≤a≤b with b≥400a, 10≤t and c<2b. Indeed this Hall range reaches at least t=88, overlapping the previous t≥26 interval. This is not a proof at t=9; the exact obstruction in AOP-Arbitrary-MinAxis-Signed-Hall-Ten-Through-Fifteen-20261230.md still applies to the original uniform construction.

Keep its exact symbols M_i,K_g,d_i,N_g,S_i,e_g,Z_g, m=floor(r/a), μ=r/a, κ=b−μ, D*=bt/(2L+t), μ_0=(b+D*)/2, d_0=2m−b, dbar=2μ−b. As before e_g=a−2+t−d_(g−1)>0, K_g>0, E≥L, r≥E, d_0>D*−2, dbar>D*−2/a. The strict balance is automatic here since t≤b and a≥88. No changes to actual split-ladder lengths, signed no-loss ending, true row counts, or the original HALL/ANCHOR geometric arguments are made.

## 1. Positivity of the literal signed receiver demand

For all t≥10, D* grows in t and dbar>10b/(4b+6)−2/a>2.435 at b≥a≥88; hence d_i≥2 and m≥b/2. Exact balanced bits give for F=μ−m and u=M_g−μ, v=d_(g−1)−dbar,
  u≤1−F, v≤1−frac(2F),
  Z_g=μ dbar−(κ−1)v−e_g u+(σ_g−σ/a),  |σ_g−σ/a|<1.
The upper bound on v can only be improved when 2F is integral.

* If t≥22, since D*≥22b/(4b+18) we have dbar>5.2. Then μ dbar>2.6b while κ+e_g<(5/2)b (as t≤b and e_g<b+t). This gives Z_g>0.
* If 16≤t≤21, then dbar>16b/(4b+12)−2/a>3.84, so μ dbar>1.92b while κ+e_g<(3/2)b+21. Since b≥88 the conclusion follows.
* If 10≤t≤15, use the exact bit split below. For d_0≥4 one already has 2b≥κ+e_g by b≥88 and t≤15, with strict slack. For F>1/2 and d_0≥2, the lower term μdbar≥1.5b against losses less than b+8.5. For F>1/2 and d_0=1, F>.7175, so the losses are less than .2825b+.2825(b+15)+1, whereas μdbar>1.2175b.
* For the remaining F≤1/2, v≤1−2F also at F=1/2 (then v=0). Thus Z_g>b(d_0/2+3F−3/2)−(t+1). d_0=1 is excluded by dbar>2.435. If d_0=2 and t=10, F>.2175, so 3F−.5>.1525 and b(3F−.5)>11. If d_0=2 and 11≤t≤15, dbar>11b/(4b+7)−2/a>2.67, so F>.335 and the same bound exceeds t+1. If d_0=3,t≥13, dbar>13b/(4b+9)−2/a>3.14, so F>.07 and the bound again exceeds t+1. Finally d_0=3,t≤12 gives μdbar≥1.5b+4.5. If v≤0 the losses are ≤b+13, sufficient. If v>0 then d_(g−1)≥4 so e_g≤b+6, and κ−1≤b/2−2.5; the losses including strict rounding are <1.5b+4.5. This finishes all cases.

## 2. Hall, sender size and literal slot capacity

The exact sign-independent primitive gives osc C≤2b+a+t≤4b. For d=min d_i choose H=2 if d≥8, H=3 if 4≤d≤7, H=5 if 2≤d≤3. Then (H−1)min S_i≥4b, giving all true Hall cuts. The owner lengths still apply since a≥4H+12. For H=2 sender size follows from max d_i≤.21b+2 and m≥b/2, using the quadratic bound below. For H=3 we have max d_i≤8 and M_i≥44>2(8+2); for H=5 we have max d_i≤4 and M_i≥44>4(4+2).

To bound true slots put z=√(a/b)≤1, x=t/b≤z, e_0=a−2+t−D*. The exact identity e_0 D*/μ_0=t(t+2a−4)/(2L+t) and 4/b≤.05 give
  D*/b ≤ z/(1.95+2z²+z) ≤ .21,
  e_0 D*/(a μ_0) ≤ (1+2z)/(1.95+2z²+z) ≤ .68 .
For the second bound, replace the numerator's −4/b by zero and the denominator's −4/b by −.05; as a function of x the quotient x(x+2z²)/(1.95+2z²+x) is increasing. Setting x=z and dividing by z² gives its displayed bound. Both final inequalities are elementary positive quadratics: .4095−.79z+.42z²>0 and .326−1.32z+1.36z²>0 (positive leading coefficients and negative discriminants). As μ_0/m≤1.21, this gives e_0 D*≤.8228 a m. The remaining exact count allowances satisfy 2e_0+D*+2≤4.21b+2≤8.47m. Thus
  (e_g−1) max d_i≤(e_0+1)(D*+2)≤(.823a+8.47)m≤(a−7)m,
where the last inequality holds at every a≥88. Since N_g−Σ_(i∈J_g)M_i−σ_g≥(a−2−H)m≥(a−7)m, this is precisely the actual signed receiver slot requirement. The original signed Hall proof then applies, completing the claimed unbounded region.
