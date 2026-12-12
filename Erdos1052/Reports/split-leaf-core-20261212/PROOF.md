# Pure-leaf forcing with a moving split-prime alphabet (2026-12-12)

Paper proof only; no Lean or official checker. Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and its two R2 children. PR42923 gives the parent and sibling; PR169273 is the merged reduction, not child proofs. Initial main 52435278f3e410401754ed0d86be4fdf7ecee4a0. Prior unsplit-one-arm-20261212, path-cap-sparse-squarefull-20261209, pure-forest-gap-20261209 and the preceding split-mass report credited; stronger odd-e mandatory cores already known. Targeted priority audit only.

## Forest and general envelope
Let n be unitary perfect, a=v2(n), and z=p^f its full prime-power components, so product(1+1/z)=2. A split odd base has at least two distinct suppliers (components whose successor is divisible by that prime), hence exponent >=2. Let R be any subset of repeated odd bases containing all split odd bases. Every odd component outside R has a unique supplier, and its full power divides that supplier's successor. The induced forest on outside-R odd components has edges from supplier to child. Along an ascending path from a leaf, consecutive labels x,y satisfy y>=2x-1. Choose one child of each nonleaf, obtaining disjoint paths starting at actual leaves. The path product is <=(x+1)/(x-1) at start x, by (1+1/x)*(y+1)/(y-1)<=(x+1)/(x-1). This permits arbitrary side children, branches, and depth. All labels have distinct prime bases.

A leaf has z+1=2^h u, h>=1, u R-smooth. Pure means u=1, forcing z=2^h-1 prime: if the prime exponent f is even, z+1=2 mod8 and >2; if f>1 odd, factoring z+1 gives a nontrivial odd factor. Mersenne prime exponent h is prime. All other leaves are mixed. A pair (h,u) labels at most one leaf. Mixed path product is bounded by the infinite product over h>=1,u>1 R-smooth of (1-2^(1-h)/u)^(-1). For s=sum_R 1/q<=1/5 its logarithm equals sum_{k>=1} [(prod_R(1-q^-k)^(-1)-1)/(k(1-2^-k))]. Nonnegative expansions justify rearrangements. Since prod(1-q^-k)>=1-sum q^-k>=1-s^k, this is bounded by the same full grid with u=5^w,w>=1. Also prod_R(1+q^-f)<=prod_R(1+q^-2)<=1+s^2 (induct using (1+x^2)(1+y^2)<=1+(x+y)^2 for xy<=2).

The full 5 grid product is <G=851/500. Multiply (2^h5^w)/(2^h5^w-2) for 1<=h<=8,1<=w<=4; the omitted factors' x=2^(1-h)5^-w sum is T=(2^-8+5^-4-2^-8*5^-4)/2. Multiply the finite product by 1/(1-T), using prod(1-x)>=1-sum x and passing to limits. Exact check.mjs verifies the rational comparison.

If neither pure leaf 3 nor 7 is present, pure path product <=P2=(32/30)(128/126)/(1-1/768)=262144/241605: include h=5,7 and all odd h>=11, whose x=2^(1-h) sum is 1/768. Thus (9/8)(26/25)G<2 and (33/32)(26/25)G P2<2 prove respectively: a>=3,s<=1/5 forces a pure leaf; a>=5,s<=1/5 forces at least one of 3,7 as an outside-R exponent-one leaf. No cap on R size, values, or outside-R exponents.

## Stronger core for designated five hub
Assume 5 in R, e=v5(n), R'=R minus {5}, s'=sum_R'1/q. Assume either (a>=7,e>=5) or (a>=8,e>=4), and s'<=1/5000; alternatively a>=7,e>=41 and s'<=1/3000. Then v3(n)=v7(n)=1. Moreover if 3 has its unique supplier outside the forest (2 or a hub), v31(n)=1. In particular the latter holds if a or e is odd. Arbitrary other single-supplier repeated powers allowed, and additional split bases can move with no cardinal cap. For only repeated odd base 5 choose R={5}, even if 5 unsplit. Both e parities and all official filters covered.

For mixed leaves with u=5^w, the 32-cell rectangle above contains exactly nine prime labels and exactly two composite prime powers 9,49. Other labels are not prime powers. With the same analytic tail, the grid product retaining only the nine prime labels in the rectangle is <M=233/200. Mixed paths from 5-only leaves have product <=M times 5/4 if 9 allowed, times 25/24 if 49 allowed. Outside the rectangle every integer candidate is included. Base 3 with f=1 excludes 9, f not in {1,2} excludes both 3 and9; similarly for 7 and49.

Remaining mixed leaves contain u=5^w v, w>=0,v>1 R'-smooth. Their x sum over h is <=(5/2)s'/(1-s') by the Euler bound. Additional hub factors have product <=1+s'^2. Combined correction <=C(s')=(1+s'^2)/(1-(5/2)s'/(1-s')). Since s'<=1/3000, none of 3,7,31 belongs to R'.

Path starting at 3 (if exponent one) has product <=C3=3/2: next cannot be 5 (hub); it is 11 or >=17. After 11 exclude 21, hence 43 or >=65. After 43 exclude 85,171 (not prime powers), hence next >=257. Caps (4/3)(18/16), (4/3)(12/11)(66/64), (4/3)(12/11)(44/43)(258/256) all equal 3/2; shorter paths also bounded. Path starting at7 cap C7=64/51: next 13 or >=27; after13 exclude25 (hub base),51,77 (not prime powers), hence next >=103. Caps (8/7)(28/26), (8/7)(14/13)(104/102) <=64/51. All exclusions valid for distinct-base prime powers. Early termination at a branch reduces abundance. If 3's supplier is outside forest its path is isolated, product 4/3.

Let P=(8/6)P2, P3=P2/(32/30). Upper bounds for forest abundance in excluded cases before multiplying by (1+2^-a)(1+5^-e)C(s'):

|case|bound|
|---|---|
|v3 not in {1,2}|P M (25/24)|
|v7 !=1, v3=1|C3 P2 M (25/24)|
|v7 !=1, v3=2|P2 M (5/4)(25/24)|
|v3=2,v7=1|C7 P2 M (5/4)|
|v31 !=1,v3=v7=1, direct supplier for3|(4/3) C7 P3 M|

In the last row 31 is absent as a pure leaf; any higher power of 31 is either nonleaf (covered by its actual path) or mixed (already bounded). Same for other absent pure leaves. Each row multiplied by the indicated source and correction factors is strictly <2 at each of the three lower threshold triples; exact comparisons checked in check.mjs and by two independent local Python implementations (Fraction with least-factor prime-power test, integer pairs with enumeration of prime powers). By monotonicity all claimed parameters satisfy strict inequalities. Apply rows in order. This proves the core. In H2 these are actual leaves; both exponents odd impossible by duplicate supply to3. The conclusion fixes a small core but supplies no upper bound on L,K,a,e. The odd-e case has stronger prior core results; the moving extra split alphabet extension is the main contribution.

## Verification and limits
Local two-method checks and the exact BigInt replay check 32 rectangle cells, 5 path exclusions, 5 path caps, 10 single-hub comparisons, 2 harmonic comparisons, 15 extra-hub perturbation comparisons. Finite arithmetic supports all-size analytic bounds, not finite search over n. No H2 witnesses, Lean/kernel/checker, official node closure or submission. Latest parent and both children read from PR42923/169273; no comprehensive lease/tree/other-agent audit. Classical pure-leaf/path background: Graham (1989), https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf.
