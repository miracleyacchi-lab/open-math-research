# RECT-H3 G21–G23: widened positive-offset bands and an O(t)-width terminal gap
2026-12-15 JST. Strict H3: 4<=a<=b<c<(a-1)(b-1); L=a+b-2, R=ceil(abc/(L+c)), E=ab-R, f(t)=t(L-t+1), d=E-f(t), sigma=RL-cE. In all theorems 2<=t<=a. Claims relative to the fixed previously recorded geometric lemmas, not a new independent proof of those lemmas or Lean proof.

G21: t>=14 and 0<=d<=floor(t^2/4)-2 imply H3.
G22: t>=14 and 0<=d<=floor(t^2/2)-2 imply H3.
G23: t>=21, w=L-4t, and
  0<=d<=min{t(t-7), floor(t^2/4)+(floor(t/2)+1)w-2}
imply H3. In particular if 0<=d<=L-2t-1 (canonical adjacent layer) then t>=21 and d<=t(t-7) suffice; only the upper 6t possible integer residuals of the positive budget 0<=d<=t(t-1) lie beyond this new near-full bound. They are NOT necessarily counterexamples or uncovered by other workstreams. G19 already gives d<t for all ranges here.

## A. Extended scalar gate (G11 with explicit dimension slack)
Use G3 as in G19: f(t)<=E gives a>=2t+1 and
 w=L-4t>2t/3-1, hence w>=9, and w>=t/2 for t>=14.
For 0<=d<=t(t-1) we have R=(a-t)(b-t)+t-d>=L+1 by the same monotonicity (at a=b=2t+1 the difference R-(L+1)=t(t-1)-d).
For a small owner group of size s<t, j=t-s, l=t-floor(s/2)=ceil((t+j)/2), A=a-s, B=b-s, den=l(l-1), z=A+B-4l>=w>=0. In fact z=w+2 for s even, z=w for s odd. A,B>=2l, j<=l-1. Define D_s=j(A+B-1-j)+d<=3den+(l-1)z+d as in G11.
We claim that
  d<=den+(l+1)z-2                                      (G)
suffices for the very same G11 ordinary-only and clean unit-bridge scalar conclusions. For rank r>=2 put x=2l-r; if x<2, delta_l(r)=0, so loss is zero. Otherwise 2<=x<=2l-2 and G8 bounds loss for e<=D_s+1 ordinary crosses by
 loss <= floor(x^2/4)*e/den
      <= (x^2/4)*(4+2z/(l-1)-1/den)
      <= x^2+xz <= (A-r)(B-r).
For a clean unit bridge the ordinary e=D_s-1 crosses leave a spare loss margin at least 3x^2/(4 den), which at r=2 equals 3(l-1)/l>=1. This pays the G2 normalized bridge penalty, needed only at rank 2. Rank one excluded by R-s-1>=A+B-1 as before. Thus G11 holds under (G). All ordinary tests are on suffixes of at most l labels (singleton l=t). Since den>=floor(t^2/4) and l+1>=floor(t/2)+1, it suffices to impose
  d<= floor(t^2/4)+(floor(t/2)+1)w-2.                   (G*)
G21 and G22 satisfy it: w>=t/2 makes RHS at least floor(t^2/2)-2 (for t odd check floor(t^2/4)+(floor(t/2)+1)t/2>=floor(t^2/2)). G23 assumes it. In the canonical adjacent layer, d<=L-2t-1 implies w>=d-2t+1. If d<=floor(t^2/2)-2, previous inequality applies. Else t>=21 gives d>=4t-2 so w>=d/2 and (l+1)w>=d; den>=2, proving (G). All three theorems have d<=t(t-1). A t-owner's cyclic external t rectangle with d or d-1 chosen crossings is independent up to the required count, by G12 coordinate specialization; for an odd residual, G13 direct clean unit bridge or unmatched variant applies, since A,B>=t+1 and d-1<t(t-1).

## B. General high-weight reservation
Let 3<=k<=floor((t-1)/2), M0=t-1-k. For every integer k<=h<=B_M0=T-k(k+1)/2, T=t(t-1)/2, there exists I subset {k,...,t-1} with weight h. Indeed m-element sums form the complete interval [mk+m(m-1)/2, m(t-1)-m(m-1)/2]. Distribute any increment over its least sum as m nondecreasing increments of bounded size t-k-m. For m=1,...,M0-1 the next interval's initial value minus current final value is k-m(M0-m)<=1 because m(M0-m)>=M0-1>=k-1. This proves coverage through m=M0. (If h<t, the single weight h is also valid.)
For k=ceil(t/2)-1, B_M0>=3t^2/8-3t/4>=t^2/4 for t>=14. For G23 choose instead the least integer k with P0=k(k-1)/2-1>=2t. This k is <=floor((t-1)/2): at t=21,22 the bound holds directly, and as t increases by 2 the triangular bound increases by at least 10 while 2t increases by 4. Minimality gives k(k+1)/2<2t+2k<=3t-1. In G23, d<=t(t-7) ensures T-floor(d/2)>=3t, hence floor(d/2)<=B_M0.
Set h=floor(d/2), e0=d mod 2 (hereafter d>=t, since G19 covers d<t). Then h>=k in all cases. G21/G22 have h<=t^2/4, so reservation holds with k=ceil(t/2)-1. G23 uses the smaller adaptive k. The remaining J={1,...,t-1}\I contains 1,..,k-1. It and every prefix have complete subset sums: in G21/G22, the intact initial interval 1,..,k-1 has total at least t-2 (true for t>=14), so each appended weight obeys the successive-interval condition. In G23 the initial total is >=2t+2>t-2.
For intermediate owner size s=t-q let l=ceil((t+q)/2), 1<=q<=t-2, K=J intersect {2,...,l-1}, P=sum K. It contains the initial interval 2,..,k-1, of sum P0=k(k-1)/2-1. For t>=15 in G21/G22 and for G23, P0>=t+2 (G20). For the sole t=14 case (G21 or G22), P0=14 but h<=48; at least one weight in 6,...,11 is in J since their sum 51>h. The first further weight within K, if any, is thus <=11, or K ends before that first further weight. Once appended the sum is >=20. For all these cases the subset sums of K contain 0,P and the full interval [2,P-2], by the base consecutive interval rule of G18 and the overlapping-interval append rule of G20: if previous sum S>=j+3, the intervals [2,S-2] and [j+2,j+S-2] overlap or touch. Therefore every amount in [0,P] can be filled using K alone, except 1 or P-1 which need one unit plus 0 or P-2. When p=ceil(H_s/P) donor groups fill a requested intermediate ordinary half-budget H_s, at most ONE unit is needed globally (final block); all full blocks use K only. This holds even if some donor groups have already spent their units on t-only bridges.

## C. Ownership groups, preload and simultaneous routing
If R>=tc, place t owners per axis and use cyclic full t rectangle, promoting unused radial labels at the end, as G12. Otherwise n=tc-R=(t-1)u+q, eta=[q>0], s=t-q if eta=1, v=c-u-eta. The tighter identities from G19:
 nL=c(t(t-1)-d)-sigma, 0<=sigma<L+c,
 u<=c(t-d/(t-1))/L<=tc/L,
 v>=3c/4-1,
 v-3u>=w/2+2d/(t-1)-1.                                 (A)
For G21, n>3t^2/8-t/2-1/2 gives u>=5 at t>=14. For G22, n>t^2/4-t/2-1/2 gives u>=3 at t>=14 (n>=42 at t=14). For G23, n>3t-3/2 since t(t-1)-d>=6t and c>L/2, hence u>=3. These bounds follow by dividing the identity for n by L and using sigma<L+c. In all cases v>=25.
D_1=(t-1)(L-t)+d, D_s=q(L-2t+q+1)+d when eta=1; T_s=s(s-1)/2. On each t-group reserve I and send it to the next t-group cyclically: its residual becomes e0. The exact remaining budget is
 u D_1+eta D_s+v e0=2(v(T-h)+eta T_s)-sigma.
If e0=0 use G12 small-unit odd pairing only (no t-only bridge, no mixed target). If e0=1 use G14 and G20 pairings of all odd small sources and t-targets; a leftover odd small source is paired with a t-target H precisely when v odd, otherwise round up the small source; pair the remaining t-targets nonadjacently by the half-list rule of G14 with one possible unmatched target receiving an ordinary unit star. Let h_m=[H exists], B_S=small/mixed slots, B_T=t-only pair/unmatched slots (zero when e0=0). Then B_S<= (u+2)/2, B_S+B_T<= (v+u+2)/2. The total extra ordinary cross epsilon is 0 or 1, epsilon congruent sigma modulo 2, hence epsilon<=sigma.
Choose B_S distinct t-donors, and H outside these and not the successor of the mixed donor if present (v sufficiently large from u<=c/4). On each B_S donor allocate all J-stars except shared unit to a singleton not its own partner(s); if H exists preload all J from H into a singleton other than its small partner. Likewise if eta=1 preload intermediate's own stars to a singleton not its partner. Withhold all B_S,H from ordinary follow-up allocations. NEW: each singleton may take up to THREE of these preloads, each <=T; its half-budget >=(D_1-1)/2>=3T. There are at most B_S+h_m+eta<= (u+6)/2 loads. At each step the number of full bins is <=floor((loads-1)/3), and at most two recipients are forbidden by the load's partners. For u>=4, (u+4)/6+2<u, so greedy selection works. For u=3, at most four loads occur; there is at most one two-ban load because three singleton owners can form at most one pair of singletons. Process this load first if it exists, then all others (at most one forbidden recipient each). Even at the final load at most one bin is full, leaving an allowed bin. Thus u>=3 suffices, with no distinct-recipient or u>=6 assumption. The other group members' ordinary graph avoids its own bridge donor and its partner's owner labels exactly as G20.
The t-only unit slots, if present, forbid at most four groups (their own owner and ordinary predecessor groups), each donor forbidden by at most two slots. Pair nonadjacency and B_T>=6 follow from v>=25 when e0=1. Hall as G14: choose B_T distinct donors outside B_S,H; for <=2 slots there are >=B_T-4>=2 neighbors and for >=3 slots all donors neighbor. Sufficient donor count, even after allowing one unit for the intermediate, follows from
 v-B_S-B_T-h_m-1-u >= (v-3u)/2-3
                      >= w/4-7/2+d/(t-1)>-1
by (A), w>=9, d>=t. Integrality gives at least u unspent units after the allowance, so there are at least u+1 before intermediate allocations. When e0=0 this conservative bound still holds. Clean unit t bridge donors are not banned for intermediate ordinary stars of weights >=2, as G20.

## D. Intermediate donor counts for all three bands
If eta=0 take p=0. Otherwise H_s<=ceil(D_s/2)<= [q(L-t-1)+d+1]/2 and p=ceil(H_s/P) with P as in B. To complete the allocation it is enough to show
  M=v-B_S-h_m-p>=u.                                     (M)
These M groups do not include intermediate donors, nor B_S or H; they MAY contain t-only unit bridges. The common count estimate (G18/G20) from u<=tc/L, c>=L/2+2, L>=4t is
 M-u>=3L/16-9/4-p.
We prove (M) in each band.

G21: h<=t^2/8-1, P>=max(P0,den/2-t^2/8). Since den>= (t+q)(t+q-2)/4,
 P>= q(t-1)/4+(q^2-2t)/8.
Thus P>=q(t-1)/4 when q^2>=2t. When q^2<2t, for t>=18 we have q<=t/3 and P0>=t^2/8-3t/4>=t^2/12. The same holds for t=15,17 by direct P0 and integer q<=t/3. At t=16, q<=5, P0=20>=5*15/4. At t=14, q<=5, P0=14>=4*13/4 for q<=4; q=5 gives l=10, P>=45-23-1=21>=5*13/4. So P>=q(t-1)/4 in every case. Since d+1<=t^2/4 and P>=P0, (d+1)/(2P)<=3/2 for t>=15 except 16; at t=16 it is <=63/40; at t=14 it is <=48/28. Consequently
 p<=2(L-t-1)/(t-1)+(d+1)/(2P)+1 <=2L/(t-1)+1/2
(check the two exceptional constants using 1+(d+1)/(2P)-2(t+1)/(t-1)<=1/2).
Hence M-u>=(3/16-2/(t-1))L-11/4>-1, minimum lower bound at t=14,L=65. By integrality M>=u.

G22: first use G21 for d<=floor(t^2/4)-2. For t>=24 and larger d, h<=t^2/4-1, P>=max(P0,den/2-t^2/4), P0>=3t^2/32 since t>=24. If q<=3t/4, P0>=q(t-1)/8. If q>=3t/4 then
 P-q(t-1)/8 >= [-t^2+tq+q^2-2t-q]/8
                  >=(5t^2/16-11t/4)/8>=0
by monotonicity of the polynomial in q. Thus P>=q(t-1)/8. Also (d+1)/(2P)<=8/3. Hence
 p<=4(L-t-1)/(t-1)+8/3+1<=4L/(t-1).
M-u>=(3/16-4/(t-1))L-9/4>-1: minimum using t>=24,L>=4t is at t=24,L=96 (> -1). By integrality M>=u.

G22 with 14<=t<=23: it remains to justify (M) for floor(t^2/4)-1<=d<=floor(t^2/2)-2, all q=1,...,t-2. This is a bounded arithmetic inequality in t,d,q, with NO bound on L,a,b,c. Put xi=t-d/(t-1), Q=max(P0,den/2-floor(d/2)-1). We have P>=Q, H_s<=[q(L-2t+q+1)+d+1]/2, and u<=c xi/L. Hence
 M-u>=c(1-5xi/(2L))-3-p
     >= (1/2-q/(2Q))L-5xi/4-2-5xi/L
              +(q(2t-q-1)-d-1)/(2Q).
Here L>=L0=4t+floor(2t/3-1)+1. The coefficient 1/2-q/(2Q) is positive in every one of these bounded triples, and -5xi/L is increasing, so evaluate at L0. The exact rational finite arithmetic check in check_constants.py gives floor(minimum) for t=14,...,23 respectively
    4,8,7,11,11,15,16,18,19,22.
Thus even at the lowest L0 this lower bound is positive. This is an exhaustive check of a finite coefficient inequality, not an enumeration of the dimensions or a rank certificate. (For eta=0, p=0 and (M) is immediate.) All dimensions of these t are therefore covered.
 
G23: first use G22 when d<=floor(t^2/2)-2. Otherwise d/(t-1)>=t/2, hence u<=ct/(2L) and P>=P0>=2t by the adaptive k. Since q<=t-2 and d<=t(t-1), q(L-2t+q+1)+d+1<=(t-2)L+3, giving
 p<=((t-2)L+3)/(4t)+1<=L/4+1.
The better u bound gives
 M-u>=c(1-5t/(4L))-3-p
     >=11L/32-13/8-p >=3L/32-21/8>0
for t>=21,L>=84. This proves (M).

Now select p groups outside B_S,H after t-only unit slots have been reserved. If final partial block requires a unit, choose its donor first, from one of those with a still-unspent unit; the preceding unit-count lower bound ensures such a donor. Fill all other intermediate reservations from distinct groups outside B_S,H, using only K. Existence p<=v-B_S-h_m holds by (M). To complete the packing, let N_j count stars of weight j still available. They all belong to t-donors. At least u units remain, and each of M>=u groups retains all nonunit weights from J. For any current remaining weight z in J, completeness of J gives sum_{j<z,j in J} j>=z-1. Therefore
 sum_{j<z} jN_j>=u(z-1).
The exact budget now gives u singleton ordinary half-bins (deduct their preloads) and one exact waste bin of capacity (sigma-epsilon)/2. Descending packing as G18 works: at each current z, total remaining vacancy >=u(z-1)+z>(u+1)(z-1), so some bin fits z. All bins completed, no self-route, no double-used star. The only shared stars are clean unit bridges. All singleton ordinary graph labels lie within t-sized donors; intermediate uses suffixes of length l only. For the small targets use extended gate A plus G2; for t-targets cyclic external t rectangle as G12, G13 unit bridge when needed; cleanliness from C. The original simultaneous nonempty-open, actual ordered epsilon perturbations, and finite integer grid arguments in G12/G14/G20 apply literally. QED.

## E. Scope
G21–G23 are partial theorems, not unrestricted H3. In canonical adjacent layer, d<=L-2t-1 and positive budget d<=t(t-1), G23 removes all except possibly t<21 or the final interval t(t-7)<d<=t(t-1). Without canonical restriction use the explicit dimension-slack condition (G*). If L<=t^2-5t+1 and t>=21, all positive canonical residuals are covered (indeed L-2t-1<=t(t-7)). With other theorems, some remaining formats may already be covered; no disjoint coverage or complete classification claimed. Low t, near-saturated positive budgets (especially u<3), ordinary residual allocation outside these conditions, and independently general negative transfer and Gale remain open. No new full original-tensor rank calculation, formal Lean certification, official acceptance or independent audit.
