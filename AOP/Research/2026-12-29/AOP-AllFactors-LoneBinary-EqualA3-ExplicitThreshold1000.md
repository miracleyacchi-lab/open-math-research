# Explicit n ≥ 1000 gate for accepted equal-three-scaled A3 all-rank theorem

Status: quantitative addendum to accepted LoneBinary-EqualThreeScaled-A3FullAllRanks (independently full PASS, 56 finite templates replay). No new geometry. Provides conservative literal threshold n0=1000 for format (2,n,n,n), both criticals, all ranks. No optimization to reduce finite remainder. Independent arithmetic review requested.

Let n≥1000. For adjacent integer critical r=floor/ceil(2n³/(3n−1)), exact polynomial division
r=2n²/3+2n/9+ε,
where ε = 2/27+2/[27(3n−1)] + (r−r_exact), so |ε|≤2 conservatively. Global room |R|≤3n−2. Set x=(2n²−r)/(2n−1)=r/n+R/[n(2n−1)], so |x−(2n/3+2/9)|≤4/n.

Write n=3m+w,w=0,1,2. Remainder t=floor(w x) is exact for n≥1000 (error≤8/n<1/9 nearest relevant integer gap):
w0 t0;
w1 t=2(n−1)/3=2m;
w2 t=4(n−2)/3+3=4n/3+1/3=4m+3.
For A3 block pairs, q=floor((r−t)/m)=2n because
s=r−t−2nm=2n/9+a_w+ε, a0=0,a1=2/3,a2=−1/3.
Hence |s−2n/9|≤3, |d−n/9|≤4, d=m−s, both positive. Exact
η=4n/3−3ε, δ=2n/3−1+3ε,
so η∈[4n/3−6,4n/3+6], δ∈[2n/3−7,2n/3+5].

## Occupancies and actual high/low relation sizes

w0/w2 normal surplus high g_s=n+2, low n−1; deficit high n+3, low n−3. w2 remainder high in row1 g_h=ceil(t/2)+2=2n/3+8/3, low g_l=2n/3−7/3. Its true room
S2=4n²−2r−t(2n−1)=2n/9−2ε+1/3≥2n/9−4>2.
Row imbalance Δ=R0−r/2 =4.5ε for w0, =4.5ε−2 for w2 (remainder difference −5/2), so |Δ|≤11. Exact κ_s=10n/3−5+1.5ε+3Δ (error≤41 from10n/3), κ_d=16n/3−9+1.5ε−3Δ (error≤45). Thus κ_s>δ, κ_d>0; all σ positive. Remainder high relation κ2=44n/9+ε−23/3−2Δ (error≤32), low coker κ2+S2>0. A2 own counts both≥2 and <n. No count asymptotic needed.

w1 singleton t=2(n−1)/3, g0=(t−4)/2=n/3−7/3, g1=(t+4)/2=n/3+5/3. True singleton room
S1=2n²−r−t(2n−1)=16n/9−ε−2/3>0.
Desired singleton primary δ_source0=0, δ_source1=−S1, exact Δ solving earlier formula:
Δ=−S1/2+(g0−g1)(t−(2n−1)/2)=4n/9+ε/2+1.
R0=r/2+Δ integer because singleton δ_source0 linear integer in R0 slope−1; this formula unique exact solution. Deficit high n+2, low n−2. Required average surplus high n+1/2+u with
u=(Δ+2d+2)/s=3+(−1−4.5ε)/s.
Since s≥2n/9−3>20, |u−3|<1/2 strictly. Thus average high between n+3 and n+4, distribute these exact integers to achieve R0. (Required sum integer; explicit row equation.) Opposite lows n−2 or n−3. Here exact κ_d=2n−9. Surplus high offset u_i=2.5 or3.5 gives κ_s=(5/3+2u_i)n+(2.5−3u_i+3ε), i.e. ≥20n/3−11, ≤26n/3+14, strictly >δ. Low coker positive.

All w: all A3 own counts n+u, |u|≤4, exact templates apply (n≥14). All high κ≤9n and opposite low σ≤12n by above, remainder κ2≤5n, σ2≤6n. Opposite simple counts ≥n−3 normal, ≥2n/3−3 remainder A2. Removing δ normal simple leaves ≥n/3−8>2, so A3 mixed lemma covers restricted ranks even if full-fiber count exceeds floor capacity (p≥2 maintained).

Singleton w1 actual matrix own g≤n/3+2, tangent rank≤(n/3+2)(5n/3−2)≤5n²/9+(8/3)n. Incoming simple count R_row−g+g_opp≤r/2+|Δ|+4≤n²/3+(5/9)n+7. Sum ≤8n²/9+(29/9)n+7<n². Thus genuine incoming independence and matrix gauge-only kernels, exact pair cross projection since g0+g1<n. Tune gives row0 residual S1, row1 full; mandatory singleton row1 pool all g1 fit deficit prefix floorκ_d/3=(2n−9)/3≥g1.

## Nested primary support sizes and reserve

Maximum required prefix ceilκ_d/3 (w0/w2 ≤16n/9+16; w1 ≤2n/3), and w2 remainder ceilκ2/2≤22n/9+17, all <3n. Distribute selected surplus-low labels among s≥2n/9−3 groups, uses per group at most ceil(3n/s)≤15 at n≥1000. Mandatory singleton labels separate and already bounded. Thus every surplus-low reserve count≥n−3−15=n−18 > δ (δ≤2n/3+5) at n≥1000. All actual simple coefficient projection restriction ranks and reserve full-spark codes apply exactly. Deficit A3 target room η≥4n/3−6>3, remainder A2 S2>2, so any needed ceil-prefix full fibers independent in target quotient. At residue e<block dim, parity/residue zero-strata codim absorbs e≤2 (or1).

## Uniform A3 primary rank-history explicit dimensions

For surplus high row0 variable primary pool, choose all deficit-low A3 labels in row0, count L≥(n/9−4)(n−3)≥n²/10 for n≥1000. (w2 remainder low row0 can be ignored/conditioned; no extra variable needed.) Actual prequotient dim D0=3L−κ≥3L−9n. High projected own A2 rank uniform witness in EqualA3 §2: at least min(g,n)−2≥n−6 distinct projected owners, rank≥2n(n−6). Thus projected constant A1⊗BC span≥D0−12n≥3L−21n for every line.

Any rank-loss locus component with codim≤2 in projective BC product has rational coefficient-line selection to P² on dense charts (linear system kernel). Some constant A1 fibre component has codim≤4 in BC; elementary projection/fibre pure span lower ≥(n−4)², loses ≤8n vector dims in BC. Thus its projected constant A1 image span≥3L−29n. If total eval-zero labels z≤L/2, previous span dim≤2L+z≤(5/2)L. Since L/2≥n²/20>29n for n≥1000, this contradicts any rank-loss component codim≤2. Hence every lost rank-increment event costs at least3 dimensions, enough for lost ≤3. If z>L/2, zero eval proper events cost≥z>L/2≥n²/20>κ. Thus uniform defect incidence of EqualA3 §2 valid at n≥1000, all actual primary max/rank-restriction theorems, no asymptotic genericity assumption. (Only surplus primary variable needed; deficit fixed prefix uses exact mixed capacity.)

All remaining conditions in accepted EqualA3 proof (finite rank opens, actual single-block motions, common prefix Gram flag, residual max-rank Schur, actual analytic minor) are purely structural and use no further asymptotic claims. Both floor/ceil have identical gate estimates. Therefore **n≥1000** suffices for full ordinary secant nondefectivity of (2,n,n,n). Below1000 not asserted by this addendum; prior finite/other family results may cover some, no brute sweep performed.
