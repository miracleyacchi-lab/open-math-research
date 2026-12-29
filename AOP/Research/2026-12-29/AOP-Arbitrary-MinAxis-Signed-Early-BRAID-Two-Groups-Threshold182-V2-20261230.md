# Exact two-group BRAID true floors for a≥182, c<2b, c−L≥10

30 December 2026 JST. Let 182≤a≤b<c<2b, L=a+b−2, t=c−L≥10 and true r=floor(abc/(L+c)). Actual affine tangent rank equals r(L+c). Independent audit requested. V2 corrects a loose one-group width intermediate bound at a182, retaining the same physical scope. Prior SHA256 ff70d803b7633aa049d325b834426f2ff89363de7779ca142356731bacd35c01. Use the already reviewed a250 signed BRAID application, SHA256 66a884de75d746c81775d912eda304c05e6751067cee5f09e74bd874d148f9ff, and the a400 amendment SHA256 a4465ae382f1ee30656bf2cbb8453f05394502c2b353ed62cbeebd7531016f19. The original true array BRAID, blob ed1bce5f5f0b099f5a553ca93d3fc7b2a593c4fb at bc1d81d8fc7d682cf829aa767a37f898dbeffad2, is identical and explicitly allows two actual disjoint satellite groups. No format or rank sweep.

At t≤√(ab) use the audited Hall bound for a≥88 (including exact t10–15). At b≥400a the audited signed Hall plus MIX/REP union supplies all remaining t, so suppose t>√(ab), b≤400a. As t<b−a+2 we necessarily have b>2a: on [a,2a], √(ab)−(b−a+2) is decreasing with endpoint (√2−1)a−2>0.

Use the exact old quantities D_*=bt/(2L+t), d₀=2m−b>D_*−2, d≥d₀, D≤D_*+2, D−d≤1, m=floor(bc/(L+c)), K_+=b−m≤b/2, K_-≥b/3−1, M_+≤2b/3+1. Since b>2a, t<b−a+2 and a≥182, 2L+t<3b+a−2<3.5b, so D_*>√(ab)/4 and m>b/2 (indeed d₀>62). Consequently d>.961D_* and, at b>100a, d>.994D_*. Also D_*≤b/3 from t<L. The exact available size is
  K_-−D−1≥b(L−t)/(2L+t)−4 ,
hence ≥a/2−5 for b≤100a (using L−t>2a−4), and >(2a−4)/3.01−4 for b>100a.

Write z=√(a/b), x=t/b, real R_*=2b+a+t and T=W+floor((W+R_*)/d) with W the total satellite size. The already checked source inequality
  R_*/D_* < [(2+z²+x)(2+2z²+x)]/x
is decreasing in x≤1 for fixed z. At x=z its upper is 4/z+4+7z+3z²+2z³; replacing z by x also gives the same function at x. This function is convex on (0,1], so check only the stated endpoints.

* At b≤100a use one group of w=ceil √(D+1)+1 and W=w. It is at most √(b/3+3)+2≤.69√b since b≥364 (squaring proves the last bound at 364 and increasing margin thereafter). Thus W/D_*<2.76/√a<.205. The convex bound for z∈[.1,1/√2] is <45, so T<W+48. For the individual width use the sharper W≤√(100a/3+3)+2<a/2−5 (left <80 at a182, right 86, and derivative margin increases), and T+6<6.9√a+54<a−3. For the first row test d₀>T+5, use b≤4a first: z≥.5 implies R_*/D_*<20, thus T<W+22 and (√a/4−.69)√b>27+2. For b>4a the same expression exceeds 72>53+2, enough with T<W+48. These inequalities are monotone after the boundary a=182; the strict margins absorb floors.
* At b>100a,x≤.2 again one group. Here D_*≤b x/(2+x)≤b/11, hence W≤√(b/11+3)+2. Also W/D_*<.205 by the preceding universal .69√b bound. As z≥.05, R_*/D_*<84.4, thus T<W+88. Both inequalities
    √(400a/11+3)+2<(2a−4)/3.01−4,
    √(400a/11+3)+96<a−3
  follow at a=182 and by comparing derivatives. This gives true size and second row with m>b/2. The first row d₀>T+5 follows from √(ab)/4−2>.82√b+93, already at a182,b18200, with increasing margin.
* At b>100a,x>.2 take two equal groups w=ceil √((D+1)/2)+1. They have joint derivative amplitude ≥D+1. Their separate maximum √((400a/3+3)/2)+2 fits within (2a−4)/3.01−4, at a=182 and monotonically. Their combined W≤√(2b/3+6)+4 gives W/D_*<.26 (use √(ab)/4 and b>18200). The alternate convex function applied to [.2,1] gives R_*/D_*≤25.536, hence T<W+27. For the actual second BRAID row, K_+−d≤b/2−1.5D_*+3. At x≥.25, z²<.01 implies D_*/b>.25/2.27, so K_+−d<.335b. Thus the required upper side is <.335b(T+1)+2.5b. Since T+1<√(800a/3+6)+32, at a=182 this is <87.1b<89.5b≤(a−3)m, and the margin increases by differentiation. At .2<x<.25 use K_+−d<.366b by D_*/b>.2/2.22; now D_*<b/9, hence T+1<√(800a/9+6)+32, and .366(T+1)+2.5<61<(a−3)/2 at a182, with increasing margin thereafter. The same universal first row comparison as in the last bullet holds.

In all three regimes T<.82√b+88. Therefore V≤3 because (2b/3+1+.82√b+88)/(b/3−1)<3 for b≥364 (isolate the square root and check monotonic margin). This is the true V in the second recipient row used above. The old first test m−T−2≥K_++3 follows from d₀>T+5; it gives each physical satellite bound w≤d+1, genuine core count p_i≥K_++3, and lower M≥K_+ with all old fixed parity choices. The original ℓ_g>0 follows from d_(g−1)≤D_*+2<t/2+2 and a≥182. The verified second test gives positive ℓ_g° as before. Both real groups retain disjoint original label subsets in common physical slots; no splitting of independent normal variables. Therefore the genuine signed restored rank is r(L+c), not merely an arithmetic dimension estimate.

This source handles t≥10 only in c<2b. Small gaps, c≥2b and a<182 are separate.
