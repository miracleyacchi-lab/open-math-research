# True all-rank min3 small-offset band, N>=162 (one exact perfect seam left)

2027-01-02 JST. Exact new actual ordinary consumer of CP1570 ruling graph and one-missing-crop final source SHA9f7f79818496318e315e18c1aa474cddf1b15b1ed9140fd5aa4f023661ef28fe (independent audit required). Original CP1304 mixed sign graph and actual old CP0284 LOWER as pinned therein. No new numerical tensor rank. Prior (3,N,N,N+1) proof and its residue supplement are superseded in this exact range by a unified scalar argument; no novelty claim for known repeated formats or previously covered large thresholds.

**Claim:** every ordinary rank expected in the actual four-factor format (3,N,N+j,N+k), integers N>=162, 0<=j<=k, j+k<=3, EXCEPT the perfect case (j,k)=(1,2) and N≡2 mod3, which this sufficient proof does NOT treat. This is 51 of 54 arithmetic residue branches; not a fraction of all AOP or new independent format count. The other (j,k)=(1,2) residues are direct perfect.

## 1. All arithmetic exact

Write actual core P=N(N+j)(N+k), w=j+k, p=jk, S=3N+w, G=S−3, F=G+1, x=P/S. Distinguish actual output width3. Let v=N mod9, J=(N−v)/9>=18. Polynomial long division gives

    27 x = 9N²+6wN+9p−2w² + C/S,
    C=w(2w²−9p).

Define f∈{0,...,26} the residue of 9v²+6wv+9p−2w² mod27, and m=(9N²+6wN+9p−2w²−f)/27. Then P=mS+D with D=(fS+C)/27 integral. There are six possible (j,k). Their f rows below give v=0,...,8:

    (0,0):  0  9  9  0  9  9  0  9  9  (C=0)
    (0,1): 25 13 19 16  4 10  7 22  1  (C=2)
    (0,2): 19 13 25  1 22  7 10  4 16  (C=16)
    (0,3):  9  9  0  9  9  0  9  9  0  (C=54)
    (1,1):  1 22  7 10  4 16 19 13 25  (C=−2)
    (1,2):  0  0 18  0  0 18  0  0 18  (C=0)

Because |C|<=54<S at N>=162, f=0 never has C<0 in these rows, and f<=26, indeed 0<=D<S and m=floor x. Exact adjacent ranks n0=floor(3x)=3m+B0,n1=ceil(3x)=3m+B1, B0=floor(3D/S), B1=ceil(3D/S). Both B values are constant per residue, since 3x−3m=(f+C/S)/9, |C/S|<1, and when f=0,9,18 we know exact sign C (including zero).
Set e_b = P−n_b−mG = D−B_b, b=0,1, exact. Every e_b affine in N on each corresponding residue. Every actual cropped core d_i→d_i−1, d_i one of N,N+j,N+k, has exact raw excess

    Lambda_i = mG − P*(d_i−1)/d_i
             = P/d_i − 3m − D.

This is affine in N since P/d_i and 3m are monic quadratics with their N² terms cancel. True cropped m lower if Lambda_i<=0, or true cropped m−1 lower if Lambda_i<=G, by prior independently audited SHORT161 LOWER; verify exact crop scopes below.

For each mixed upper (B1=1,2) use h=e1 true full upper. Each lower B0=1 uses h=e0. For lower B0=2, all treated branches have e0>=2G/3, thus one true donor of increment2, two recipients, choose h=ceil((2G−e0)/2)<=e0, exact Ktot<=2h. No shaved upper. Direct B=0 lower and B=3 upper (including perfect B=0 direct both) simply choose uniform owner populations m or m+1 and no graph needed.

For mixed endpoints, exact arithmetic determines k_i=0 if Lambda_i<=0 for all J>=18 in that residue, else k_i=1 with 0<Lambda_i<=G. Use CP1570 crop when k_i=0, one-missing-crop projection loss d_i+1 when k_i=1. The doubled tested h bound 2h<=2(R_i−1−(d_i+1)k_i), R_i=G−d_i+1, is checked as 2*e_b <= RHS for full h, or 2G−e0<= RHS for ceil/2 lower (equivalent because RHS=even). All these comparisons, the Lambda signs/bounds, all positive mixed signs, and 3e0>=2G for mixed lower B=2 are affine in N once f,B fixed. Thus for each inequality F(N)>=0 it suffices exactly F(162+v)>=0 and F(171+v)−F(162+v)>=0. These are not sample extrapolations of nonlinear quantities. The attached exact standard Python integer script implements the affine checks and outputs the fixed residue tables in LOG.txt. 51/54 pass; 3 excepted branches v=2,5,8 of (1,2) have perfect f=18 and B0=B1=2, e=2G/3=2N, requiring h=2N. R_i for largest two factors are 2N and 2N−1, so our ruling sufficient gate fails; **no actual defect conclusion**. Their ranks remain outside this proof. All other rows have crop modes 000, 110, 100 or direct as log.

## 2. True physical providers and capacities uniform

Actual original sorted core (N,N+j,N+k), and every one-dimensional cropped physical core after sorting, have min>=161, largest<=N+3<=17*(minimum), largest<=sum of smaller−2. In strict cases they are genuinely short strict (upper original unbalanced bound also satisfied since N>=162); largest-square cases use the actual largest-square LOWER branch of CP0284. Exact historical LOWER source SHORT161 SHA6881322c41d4ace50f45a8f8b9fb7ca0fc1e64318b3de494210b3c4c85983697, accepted prior audit SHAe57192ac998d672f70e519b1ac4544c6783a78b565c214c3189c238ab145cb4a at Git7239926c0fc68b49a6cee424e31526f08dbd4a53. No inherited strict PAPER upper. Thus the scalar crop inequalities give true actual m or m−1 independent cropped ordinary tangents, not presumed ranks. Original core m+2 independent because P/F−x=2P/(FS)>=2N³/[(3N+1)(3N+3)]>2, so m+2 below true original lower cutoff. This also supplies all direct populations.

For all rows m>=N²/3−1, x<= (N+3)²/3, G<=3N, F<=3N+1, R_i<=2N+1. At N>=162 the literal inequalities m>=2G+1, m−1>=ceil(3G/2), and m+2R_i <= (N+3)²/3+4N+2 <= N²<=P/d_i hold (each by expanding a quadratic with positive coefficients after N=162+z). For mixed n=3m+B, B=1,2, and any used s=1,2, N_free=n−2m−s>=m−1, so original CP1304 free N_free>=kappa_s (kernel kappa_s=sG−e<=ceil(3G/2) by standard donor choice); owner m+s−1>=kappa_s; N_free+e>=F and R_i<=N_free+e. Pure append mF+m+s+R_i<=P follows by exact P−mF−(m+s)=N_free+e. Ordinary CP1570 crop guard m+R_i<=P/d_i and actual one-missing crop guard m−1+(R_i+1)+R_i<=P/d_i both follow from above. The chosen h from §1 obeys h>=1 and h<=e. For full h, original CP1304 mixed rank incidence consumes the exact standard populations; shaved lower only where its exact injection budget Ktot=2G−e0<=2h proved. Every factor has true ruling graph coverage under its own verified crop provider and h test, then common graph pure-span and true physical Schur by the actual CP1300/1304 theorem. Direct endpoints trivially raw independent/full respectively from actual core provider plus radial spanning; in perfect B=0 all slots exact. Thus both required rank criticals attained in every claimed branch, and all ordinary ranks follow by deletion/appending (monotonic tangent spans). This proof concerns only the specified actual three-growing-factor min3 band, not arbitrary near-equal dimensions or the untouched perfect seam.
