# Extension of the virtual-slot theorem: all independent-mark counts

Together with the odd virtual-slot manuscript this proves the same exact formula for **every odd h>=13 and every K>=h with A,d>=K**. This is a local theorem; the need to fit such blocks into a global expected-rank budget remains.

Only the marked square needs extension. As before, solve it at the floor with its residual embedded under one further ordinary evaluation. All costs below are in actual h-output evaluations. The strip proof is unchanged. We use the same notation; in particular Y is the count of remaining within-part off-diagonal cells.

* K=h. The lambda labels form a basis. The scalar kernel dimension 2h-2 is allowable by projected-product dominance on the off-diagonal graph. At each label its 2h-2 incident coordinate functionals restricted to a generic such plane are independent, simultaneously by openness. Thus every lambda contraction is zero. Dimension cost is exact.
* K=h+1. Take u=v=K/2. Then b=(h+3)/2, r=(h-1)/2, m=2, Q=hK, B0=K. The cross and projection requirements hold unchanged. In the scalar stratum at least two labels survive, forcing at least 2(K-2)-2>=K cells zero. In higher rank 2(v-1)+m=K, and we need S<=t(K-p-2). For t=0 this is immediate. For z>=3 the existing bound gives it whenever S>0; K-p-2=t+z-1>=0. For z<=2 and p<=v use S<=K(v-p) and t>=K-3-p. In fact
  (K-4-p)(K-p-2)-K(v-p)=(p-(K-6)/2)^2+K²/4-3K-1>=0
  for K>=14. If p>v then S<=0 and t>0 implies K-p-2>=0. This proves the claim.
* K=2h-2. Split deliberately as h-2,h. Now b=2h-4, r=m=0, Q=4h²-12h+12, B0=4h-11. The same cross and incidence inequalities hold: Q/h>=K+1 and >=2h-2, B0<=2K-3, and three surviving labels force >=3(2h-8)>=B0 zeros.
* K=2h-1 or 2h. Use three parts of sizes a<=b'<=c differing by at most one, except for h=13 where the respective triples are (7,9,9),(8,8,10). For each ordered pair of parts i,j apply the same rectangle construction independently with X=i*j, b=ceil(2X/h), r=bh-2X. In each rectangle use only its i+j labels (the local relation count is i+j-h); all are full spark. The part sizes are between (h+1)/2 and h-2, hence max(i,j)<b<=i+j-2: the latter follows from 2ij/h<=i+j-2 by checking the four corners of that size interval. In every case r<=h-2. Indeed for h>=23 write 3i=2h+delta_i with -3<=delta_i<=2. The forbidden residue 2ij=1 mod h would give 2 delta_i delta_j=9 mod h, impossible by parity and absolute difference at most 21. Smaller h are tabulated below.

The remaining scalar system consists of Y=sum i(i-1) cells and m<=6 virtual slots, one per nonzero r, with Q=2Y+sum(h-r) over these slots. The differential lower bound is 2K-3 from the three connected diagonal graphs. The incidence proof is identical with classes grouped **within each of the three parts**, using

    B0=ceil(Q/h)<=2K-4,
    Q/h>=K+1+m and Q/h>=2(c-1)+m,
    5(2a-6)>=B0.

Indeed at least five labels survive for p=1, and the higher rank bound follows directly with no exceptional sharpening. For h>=23,
    2(K²/3-K)<=2Y<=2(K²/3+2/3-K).
Thus Q/h>=8h/3-20/3>=K+7 and Q/h<=8h/3+2+10/(3h)<=2K-4. Also 2(c-1)<=K+1, and 5(2a-6)>=20h/3-40>=2K-4. Direct integer substitution for smaller h gives (h,K,a,b',c,Q,m,B0); none of the three pair products doubled is 1 modulo h:

    13 25  7  9  9  420 6 33
    13 26  8  8 10  442 6 34
    15 29  9 10 10  514 2 35
    15 30 10 10 10  570 6 38
    17 33 11 11 11  684 6 41
    17 34 11 11 12  748 6 44
    19 37 12 12 13  878 6 47
    19 38 12 13 13  950 6 50
    21 41 13 14 14 1096 6 53
    21 42 14 14 14 1176 6 56

## Induction

Given a solved core of K>=h+1 labels, add h new labels. Split the old labels into groups of sizes u between (h+1)/2 and h-2 inclusive: all integers >=h+1 occur, since the intervals [j(h+1)/2,j(h-2)] for j>=2 overlap or touch. Each directed h-by-u rectangle between new and old groups has b=2u<=h+u-2, b>h, r=0. The virtual-slot rectangle construction therefore kills each at exact cost, using just its h+u labels. The new h-square is killed exactly as above. The original K-square retains its floor and next-evaluation properties; finite open conditions on the same generic lambdas coexist. This proves the induction step. The cases h+1 through 2h furnish a full set of bases, and K=h was handled separately. No claim is made here for dependent marks or arbitrary global H3.
