# Mixed true nodal blocks close the wide outer shoulder at a≥161

30 December 2026 JST. Let 161≤a, 2b≤c≤12b/5, L=a+b−2, and true r=floor(abc/(L+c)). The actual tangent sum is independent if b≥609a at 161≤a≤163, or b≥637a at a≥164. This is a physical mixed-block upgrade of the independently checked seven-node integrated trace proof AOP-Arbitrary-MinAxis-Signed-Integrated-Trace-Seven-Nodal-Outer-Shoulder-Threshold182-20261230.md (SHA256 efb18a62517875277a92e9829ece36b3ce3b397eb48b7455a4098496b7f61562). All normalized actual code and exact telescope steps are unchanged. Only the grouping at actual external sample nodes and the finite rank-incidence penalty are improved. No tensor scan or Lean. Independent audit requested.

## 1. True varying node groups, exact fiber and bootstrapped codimension

Let n=floor(r/c)≥47, g=ceil(n/12), G=n−g, N1=a+G−1. Partition n external nodes into g genuine disjoint groups of sizes floor(n/g) or ceil(n/g), so every group has size at least 3 and at most 12. We have n=G+g≤a+G, and every saturated column degree and complementary allowance is at least n as in original LINEAR_NODAL, exact blob bb1a237c8e8953486b73cbf3d6b17b2ddfcff86d at the original pinned source. Thus actual U,V at all these n specified nodes can be prescribed independently before imposing the relations, by the same interpolation argument on both actual matrices. Marked-location differential/sample losses and GL gauge still hold; no same-factor property depends on equality of group lengths. At group size l_j require the same product at its actual nodes. For common rank k−z_j, genuine fiber codimension is
  (l_j−1)k(b+c−k) + z_j[(c−b)−(l_j−2)u] + z_j²,     u=b−k.
Indeed choose one common rank k−z_j matrix, then each node provides a k-plane containing its image and a basis of that containing plane; remaining actual V unique. The proof is exactly the old independent-evaluation fiber formula, with one separate integer z_j per group. Actual group costs add. Initially use loss ≤(l_j−3)uk since c−b≥b≥u and z_j≤k. Summation makes the coefficient of u equal to G−1−sum(l_j−3)=2g−1 in the original nodal inequality. For sharp intermediate bounds retain instead squared loss ≤max(0,10u−(c−b))²/4 by completing the square in each actual z_j. With full group contributions kept and loss divided by k, the same exact signed incidence inequality is
  (G−1)u <
    (a−2)r/b + (c−b)(r/b−e/k)+2N1+Δ/b
    + [g/(4k)]·max(0,10u−(c−b))² .
Here Δ=abc−r(L+c) and r/b−e/k≤min(1,u/k) as before. This follows by summing the exact same true sample codimension 2k(r−N1), gauge k² and matrix-scaling one, with loss added rather than discarding any samples. When 10u<b the group penalty vanishes outright. This count is on polynomial matrices with the original saturated actual factorization, not arbitrary independent tangent planes.

Throughout a≥161,b≥609a:
 .666a<r/b<.706a, .29397a<r/c, .29397a<Q<.334a, Δ/b<5,
 2N1<2.612a, g<.034a, 2g−1>.0417a, G−1>(.26947−2.834/a)a.
For the last expressions use floor loss n>.29397a−1, 11n/12−11/12≤G≤11n/12, r/c<a/3 and a≥161. The exact reciprocal lower 1/(3.4+1/609)>.293975 with loss ≤1/c after flooring gives .29397; the same continuous lower gives Q.

The crude nodal coefficient and r/b−e/k≤1 give
  u/b < .706/(.0417·609)+1.4/(.0417·161)+(2.612+5/161)/(.0417·609·161)<.238.
Set d0=.26947−2.834/161>.25186. With c−b≥b, a genuine current bound u/b<x adds at most .034 max(0,10x−1)²/[4(1−x)d0] to the bound for u/b, by the squared term above. The non-penalty part is <.039235 (insert d0 instead of .0417 in the preceding expression). At x=.238 the improved upper is <.124; at x=.124 it is <.042. Thus 10u<b and the true full nodal cost is valid. Apply the sharper r/b−e/k≤u/k, with (c−b)/k<1.4/.958<1.462. When 161≤a≤163, n≥47 implies G−1≥42 and therefore
   u/a < (.706·163+1.2+5/161)/(42−1.462)<2.87.
For a≥164, use effective coefficient >.24327 a from .26947−(2.834+1.462)/164>.24327. This gives u/a<.706/.24327+1.2/(.24327·164)+5/(.24327·164²)<2.935. In both bounds 1.2a suffices for the linear term since 2N1<2.612a and (a−2)r/b≤.706a²−1.412a. The genuine k−z<2 and actual Hessian argument still give m<a+u. Hence m<3.89a in the first range and m<3.95a in the second. In particular old exact-contact conditions m≤b−K+1 and r−K≥a hold for K=ceil(E/(b−1))≤a. The signed telescope gives H<(Q+1.007)m. Take ρ=8m; H+ρ<am as Q<.334a.

## 2. Physical analytic-shadow certificate with the new constants

On the actual coordinate column, q>.29397a−1 and q<.34a by floor/ceiling E/b. The latter uses E/b≤a(1+1/609)/(3+1/609)+1/b and a≥161. N0=r−a>.665ab and hence N0/ρ>a. The same isotropic normalized actual code and true moving-radial upper give
  δ<δ_U(a)=1/8+m0/B + [1+1.007/8+1.007 m0/B]/(.29397a)
where m0=3.89,B=609 in the first range, m0=3.95,B=637 in the second. Normalize actual basis-code lines by GL and use the same exact (d−ρ)(ρ−1) parameter budget, then filtered integral inequality of the seven-node proof. The weighted first-projection germ bound now is h/3−.0166a with R=1+.0166a. Exactly as in the old proof, up to h≤3R use the v germs; on the next ranges ending at 21R/4,15R/2 use degree six and four, and on [15R/2,9R] quartic initial lex split into at most four earliest-variable blocks with the same coefficient support restriction. On [9R,12R] use degree three, and afterward at most twelve cubic earliest-variable blocks, deleting one leading variable per block, so the minimum factor is (h−8)/3≥h/3−.0166a since 3·.0166a≥8. At h≤9R the quartic block factor (h+1)/4 meets h/3−.0166a since 9R≤3+12·.0166a. The five capacity tests at threshold a=161 are, respectively, binom(3R+6,6), binom(21R/4+4,4), 4 binom(15R/2,3), binom(9R+3,3), 12 binom(12R−9,2), all >7169>31.6a=5087.6. They grow after dividing by a by the same positive linear-factor derivative comparison as in the accepted analytic-shadow proof. Hence every actual component satisfies the new affine bound, with no label deemed generic after conditioning on its unknown code vector.
 
The exact same normalized integrated inequality is now
   3δ ≥ 1−(1+.0498a)/q−a/N0 − δ qρ/N0 −(δ−1/q)ρ(ρ−1)/N0.
Preserve −1/q. Substitute δ≤δ_U and the valid column bounds; sufficient strict contradiction is
   3δ_U + δ_U·.34·8m0/(.665B)
       +max(0,δ_U−1/(.34a))(8m0)²/(.665B)
   < 1−(1+.0498a)/(.29397a−1)−1/(.665Ba).
At a161,B609,m0=3.89 the left <.79772 and the right >.80533; at a164,B637,m0=3.95 left <.79034 and right >.80580. For each fixed pair (B,m0), the left decreases with a (also δ_U−1/(.34a) does), right increases. Summing actual column q dimensions gives the same contradiction to the moving-radial upper. Thus no true floor defect exists in the stated newly broadened shoulder.
