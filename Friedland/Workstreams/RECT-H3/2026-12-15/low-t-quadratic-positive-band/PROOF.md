# RECT-H3 G19–G20: smaller t and the complete quadratic positive-offset band
2026-12-15 JST. Strict H3 dimensions 4<=a<=b<c<(a-1)(b-1); L=a+b-2, R=ceil(abc/(L+c)), E=ab-R, f(t)=t(L-t+1), d=E-f(t), sigma=RL-cE. All claims relative to fixed, previously recorded geometric lemmas G2/G3/G8/G9/G10/G11/G12/G13/G14/G16/G17/G18. No new Lean verification, no claim of full H3.

**G19.** If 14<=t<=a and 1<=d<=t-1, strict H3 holds.
**G20.** If 14<=t<=a and d is odd with t<=d<=2floor(t^2/16), strict H3 holds.
Together with G9 (d=0), G12 (even 6<=d<=2floor(t^2/16)), and G19, this proves the ENTIRE band
    14<=t<=a, 0<=d<=2floor(t^2/16).
This reduces the prior full quadratic-band cutoff 128 to 14. For t=14,15 the even part is justified in §5. The band remains a sufficient condition, not arbitrary H3.

## 1. Shared arithmetic and an improved preload rule
Write w=L-4t. As in G3 §3.1 the inequality f(t)<=E<=abL/(L+b+1) implies a>=2t+1 and
 P(w)=8t^3-6t^2 w-16t^2-6t w^2-18t w-8t-w^3-4w^2-4w<=0.
The polynomial is strictly decreasing for w>=0. At w=2t/3-1 its value is
 (28t^3-390t^2+126t+27)/27>0 for t>=14, because 28t-390>=2.
Consequently w>2t/3-1, in particular w>=9 for t>=14 and w>=10 for t>=15.
R>=L+1 follows from R=(a-t)(b-t)+t-d at a=b=2t+1 and monotonicity; d<=max(t-1,2floor(t^2/16)). Also c>=L/2+2.
If R>=tc, the G12 full external t-rectangle cycle gives the conclusion because d<=t(t-1).
For R<tc write n=tc-R=(t-1)u+q, 0<=q<=t-2; eta=[q>0], s=t-q, v=c-u-eta. D_1=(t-1)(L-t)+d; D_s=q(L-2t+q+1)+d when eta=1; D_t=d; T=t(t-1)/2, T_s=s(s-1)/2. Exact original budget as G18. In particular
 nL=c(t(t-1)-d)-sigma,
 u<=c(t-d/(t-1))/L,                      (A)
 v>=3c/4-1.
For G19, n>t(t-2)/2-1 gives u>=6 when t>=14. For G20 the G12 estimate n>(7t^2/8-t-3)/2 gives u>=6 for t>=14: at t=14 its lower bound is 77.25, so n>=78; for t>=15 the bound exceeds 6(t-1). These inequalities also give v>=25, so t-slot Hall bounds below are valid.
The scalar G11 argument for small sources applies in both theorems: for G19 t=14 and all larger t the short bound d<=t-1<=l(l-1)/2 holds, with l=t-floor(s/2) and A=a-s,B=b-s>=2l; and R>=L+1 as above. Its proof uses these inequalities only, including the rank-two spare and rank-one radial exclusion. For G20 G11 applies under its quadratic bound (odd parity allowed as in G14). G16 applies to G19's bridges, G13/G2 to G20's unit bridges.

In either construction let B_S be the count of slots involving a small partner as defined in G17/G14, h_m=[mixed t target H exists]. Then B_S<=(u+2)/2. Each B_S donor's stars other than its bridge and any cyclic I-reservations are preloaded to ONE singleton not its partner(s). H's remaining J-list, if present, preloads to a singleton not its mixed partner. If eta=1 the intermediate's own stars preload to a singleton not its partner. These are B_S+h_m+eta<=(u+6)/2<=u loads, each <=T. The only forbidden recipients of each load are at most TWO singleton partner groups (for H and intermediate at most one). Unlike G18/G14 allow each singleton to receive up to TWO such loads. Greedily choose a recipient: at the last step at most floor((u-1)/2) bins can already have two loads; together with at most two bans their count is <u for u>=6. Every singleton's ordinary half-budget is >=(D_1-d)/2>=3T by L>=4t, hence even two loads fit. This ensures cleanliness: the partner's ordinary graph never uses its own bridge donor, or its partner's owner group. For small mixed bridges choose H outside B_S; in G20 additionally exclude the successor of the mixed donor, as in G14, possible since v>=25 and B_S<= (u+2)/2, u<=c/4. Withhold B_S donors and H from subsequent ordinary allocations, and withhold intermediate's own stars, as before. No extra cleanliness condition demands distinct preload recipients.

The slot counts and parity from G17/G14 apply unchanged: B_T<= (v+1)/2 is the t-only slot count, B_S+B_T<=(v+u+2)/2, and at most one odd oversupply epsilon<=sigma. Each singleton ordinary demand is an integer half-bin after the bridge or oversupply subtraction. Let H_s be the intermediate ordinary half-budget (zero if absent), H_s<=ceil(D_s/2). Put l=ceil((t+q)/2) if eta=1 and den=l(l-1). We have den>=q(t-1) and d+1<=t in G19. The useful refined bound, from (A), is
 v-3u>=c(1-4t/L)+4cd/((t-1)L)-1
       >=w/2+2d/(t-1)-1.                  (B)

## 2. G19: direct shared weight d; improved intermediate and unit bounds
Follow G17/G18, no cyclic I-reservations. Use shared weight 1 on small-small pairs, shared weight d on t-t pairs and a possible mixed pair (odd d), and ordinary weight ceil(d/2) on the possible unmatched t-target. Intermediate uses K={2,...,l-1}, capacity P=den/2-1 per t-donor, and at most one unit star in its final group as in G18. Let p=ceil(H_s/P), zero if eta=0.
For q>=2, den-2>=q(t-2); for q=1, den-2>=t-2 because l>=ceil((t+1)/2) and t>=14. Also den-2>=t. Thus
 p<= [q(L-t-1)+d+1]/(den-2)+1
   <=(L-t-1)/(t-2)+t/(den-2)+1
   <=L/(t-2)+1.                          (C)
Let M=v-B_S-h_m-p. From G18's estimates (only u<=tc/L, L>=4t,c>=L/2+2),
 M-u >= (3/16-1/(t-2))L-13/4 >1,
 M-B_T >= (1/8-1/(t-2))L-7/2 >-1.
For t>=14 and L>=4t+9, the coefficients and L lower bound increase, and at t=14,L=65 the respective bounds are >3 and >-1. Hence M>=u+1 and M>=B_T. Reserve intermediate p donors first, then select B_T distinct donors in the M groups. Hall excludes only the t-owners themselves (no ordinary tests on paired t-sources), as in G18. Cleanliness and the geometric gates are exactly G17/G18 with the more flexible preloads.
For d>=3, at least M-1>=u lists remain complete after removal of a single pair-star of weight >=3 (discard the possible unmatched donor); the G18 aggregate smaller-star inequality (P) holds.
For d=2, h_m=0 and N_1>=v-B_S-2, hence N_1-2u>=L/16-13/4>0 since L>=65. At least M>=u groups retain all weights >=3; G18 (P) holds.
For d=1, N_1>=v-B_S-B_T-h_m-1, so (B) gives
 N_1-u >= (v-3u)/2-3 >= w/4-7/2+1/(t-1)>-1,
if w>=10. By integrality N_1>=u. For w=9 only t=14 is possible, and d=1 here gives L=65, E=729, a+b=67 and 29<=a<=33. The integer interval max(b+1,floor(abL/(E+1))-L+1)<=c<=min((a-1)(b-1)-1,floor(abL/E)-L) has respective endpoint pairs (39,33),(38,33),(37,34),(36,34),(35,35) for a=29..33. The only admissible case is (a,b,c)=(33,34,35), with (u,q,v)=(7,6,27), D_1=664, D_s=265, hence mixed=1, B_S=1, B_T=13, and v-B_S-B_T-h_m-1-u=4>=0. This is a finite arithmetic check of the same general allocation gate, not a finite rank certificate. At least M>=u groups retain all weights >=2, proving (P) again. The exact budget, descending packing into u singletons and one waste bin, and G18 §5 geometric gates give strict H3, including the actual tangent and integer-grid conclusion. QED G19.

## 3. G20: retain the cyclic ordinary I-stars, permit overlapping ordinary-donor groups
Take odd d>=t, d<=2floor(t^2/16), t>=14. Put h=(d-1)/2, k=ceil(t/2)-1. G10 gives I (for t=14,15 we have h<t, so simply I={h} and J is complete) of total weight h and J={1,...,t-1}\I with complete prefix subset sums, with I contained in [k,t-1]: if h<t it is {h}, and h>=k; otherwise G10 constructs it in [k,t-1]. Send each I-list to the next t-group cyclically. Each t-target has ordinary residual 1. G13 applies to its SINGLE external t-rectangle, including the unmatched variant. After I reservations the exact budget is uD_1+eta D_s+v=2(v(T-h)+eta T_s)-sigma.
Use the G14 unit pairings, possible mixed H and unmatched t-target, and the improved preloads of §1. For t-only slots pair nonadjacent t-targets by the G14 half-list cyclic pairing. Every slot forbids at most four donor groups (its owners and predecessor groups); each donor is forbidden by at most two slots. B_T>=6 since v>=25. Hall applies to any B_T donors outside B_S,H: one or two slots see at least B_T-4>=2 donors; >=3 slots see all. All costs are unit stars. Unlike G14 we need NOT reserve mutually disjoint t-bridge donors and intermediate ordinary donors. The latter sends only ordinary stars to the intermediate, not to either partner of any t-only bridge. Therefore shared t-bridge donors may also supply the intermediate with stars of weights >=2; at most one further unit star may be needed and is reserved on an unspent-unit donor. Cleanliness for mixed or small-small slots is preserved since B_S and H remain excluded from ALL such intermediate donors.
To justify availability before choosing slots, the number v-B_S-B_T-h_m-1 of units left even after allowing one for the intermediate obeys
 v-B_S-B_T-h_m-1-u >= (v-3u)/2-3
      >= w/4-7/2+d/(t-1)>-1                       (D)
by (B), w>=9 and d>=t (d/(t-1)>1). By integrality the number of remaining units after the extra allowance is at least u. Thus choose t-bridge donors and match them now, leaving at least u+1 units unreserved outside B_S,H.

## 4. Intermediate reservations in G20 use at most one unit globally
When eta=1 put K=J intersect {2,...,l-1}, P=sum K. This list contains all weights 2,...,k-1. On that initial segment all subset sums 0,P0 and [2,P0-2] occur (G18 proof). P0=(k-1)k/2-1>=t+2 for t>=15 (check t=15,16 and both parity subsequences; increasing t by 2 increases P0 by k>=7). For t=14 we have h>=7 and I={h}, so use the intact segment 2,...,6 with sum 20>=t+2 instead. Each subsequent chosen weight j<=t-1 can be appended: intervals [2,S-2] and [j+2,j+S-2] overlap or touch because S>=P0>=j+3, giving [2,S+j-2] and endpoints 0,S+j. Thus the same property holds for K; any residual in [0,P] is filled by K alone except 1 or P-1, which need one unit plus 0 or P-2. Each full block uses K, at most one final block uses a unit. Choose that final block first from an unspent-unit donor if needed, possible by (D), then choose any remaining p-1 donors outside B_S and H. If no unit is needed choose any p donors there. This is valid even when some selected donors have their unit already reserved by a t slot.
We verify donor count. den=l(l-1)>=56 (t>=14), h<=den/4 by the G11 bound. Therefore P>=den/4-1>=(13/56)den. With d+1<=den/2+1 and den>=q(t-1),
 p=ceil(H_s/P)
 <= (28/13)[(L-t-1)/(t-1)+1/2+1/56]+1
 <= (28/13)L/(t-1).
If eta=0 set p=0. Define M=v-B_S-h_m-p, groups outside B_S,H and intermediate donors, WHETHER OR NOT they received a t bridge reservation. As in G18,
 M-u >= (3/16-28/(13(t-1)))L-9/4>-1,
since t>=14,L>=65 and the minimum lower bound at t=14,L=65 is greater than -1. By integrality M>=u, more than enough groups for intermediate reservations. These M groups have all weights in J except possibly their unit star.
Remaining unit count N_1>=u by (D). For any remaining current star w>=2 (necessarily w in J), completeness of J gives sum of its weights j<w at least w-1. Each of M>=u groups retains every nonunit smaller weight in J; adding N_1>=u shows sum_{j<w} j N_j>=u(w-1). For w=1 vacuous. Therefore the very same G18 aggregate descending packing works for all remaining singleton half-bins and a waste bin of capacity (sigma-epsilon)/2. All preloads and ordinary allocations use distinct stars; only the unit bridges are shared by two recipients. Every small target has G11 incidence and clean G2 bridge if required, every t-target uses G13/G2 or its unmatched variant exactly as in G14. In particular using an intermediate ordinary donor on a t-bridge donor group does not alter the t-source's ordinary graph, which remains solely on its predecessor. Simultaneous opens, actual ordered perturbation and integer-grid interpolation are G14 §6/G12 §6. QED G20.

## 5. Even d at t=14,15: extension of G12
For these two t and even 6<=d<=2floor(t^2/16), h=d/2<t. The G10 construction is simply I={h}, with h>=3, so J and every prefix are complete. All G11 estimates remain valid because 2d<=den, R>=L+1, A,B>=2l and l>=8. The G12 §1 lower bound gives u>=6 by §1 above. Its cyclic I reservations, small odd pairings, preloads (or §1 of this proof), and intermediate ordinary allocation use the same bound p<=2L/(t-1)+2. The G12 §4 inequality gives v-B_0-p-u >= (3/16-2/(t-1))L-11/4. For t=14,L>=65 the lower bound is -9/16>-1; for t=15,L>=69 it is positive. Thus integrality gives v-B_0-p>=u. G12's descending packing and geometric argument apply without change. With G19, G20 and G9, we have proved every integer 0<=d<=2floor(t^2/16), 14<=t<=a.

## 6. Limitations and next target
Theorems extend coverage in the positive-offset workstream without parity, divisibility or a>=3t restrictions and preserve all earlier results. Neither t<14 nor d above the quadratic bound (unless another theorem applies) has been solved in general. The source's fixed geometric gates and arithmetic are inherited and not independently formalized here. Separate general Gale and negative-receiver workstreams are not claimed solved. In particular local rank/data replay does not certify unrestricted H3.
