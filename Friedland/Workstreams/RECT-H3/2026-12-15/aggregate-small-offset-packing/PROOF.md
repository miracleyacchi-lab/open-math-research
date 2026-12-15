# RECT-H3 G18: aggregate residual packing, all small offsets at t>=22
2026-12-15 JST. Strict formats and definitions of G17; fixes the wasteful requirement of u untouched groups after all reservations. Mathematical proof relative to the fixed G3/G11/G16/G17 lemmas, not a Lean certificate.

**Theorem G18.** For every strict H3 format 4<=a<=b<c<(a-1)(b-1), set L=a+b-2, R=ceil(abc/(L+c)), E=ab-R, f(t)=t(L-t+1). If 22<=t<=a and E=f(t)+d, 1<=d<=t-1, then rectangular H3 holds, i.e. the R tangent spaces span the ambient tensor space (and the generic rank is R). No further parity, divisibility, a>=3t, or asymptotic assumption.

## 1. Arithmetic and initial reservations
Use G3 and G17: a>=2t+1, L>=4t+(t-1)/2, R>=L+1. The hypothesis of the G11 scalar rank gate d<=2floor(t^2/16) holds. If R>=tc, the G17 cyclic prefix construction applies. Otherwise let
n=tc-R=(t-1)u+q, 0<=q<t-1; eta=[q>0], s=t-q, v=c-u-eta.
There are u singleton sources, eta intermediate sources (size s), v t-sources. For sigma=RL-cE, 0<=sigma<L+c,
D_1=(t-1)(L-t)+d, D_s=q(L-2t+q+1)+d, D_t=d,
T=t(t-1)/2, T_s=s(s-1)/2. Exact budget:
uD_1+eta D_s+vd=2(vT+eta T_s)-sigma.
Also c>=L/2+2. Since R>=cE/L, u<=tc/L (indeed n<=c(t(t-1)-d)/L). And n>c(t(t-1)-d-1)/L-1>=ct(t-2)/L-1>t(t-2)/2-1, so u>=10 for t>=22. v>=3c/4-1, hence more than enough t-targets (in particular the t slots below number >=3).

Carry out exactly G17 steps 1–2:
- Odd small demands are paired by weight 1 bridges. A leftover odd small demand is paired with a t-target H by weight d if d and v are both odd; otherwise the small demand is rounded up by 1. Write h=[H exists].
- Other t-targets are paired by shared weight d, with an ordinary weight ceil(d/2) for a possible unmatched t-target. There is at most one odd oversupply epsilon, and epsilon<=sigma by parity.
- B_S small bridge slots use distinct t-donors; B_S<=(u+2)/2. On each such donor reserve its bridge and preload every other star into a distinct singleton not a partner, not the H preload recipient nor singleton #2. H's entire list, if present, is preloaded to a singleton not its partner. The intermediate's own stars are preloaded to singleton #2, never its partner. G17's greedy preload argument applies since u>=10 and each singleton's ordinary half-budget >=(D_1-d)/2>=3T.
- Write H_s for the ordinary half-budget of the intermediate, 0 if absent. In particular H_s<=ceil(D_s/2); there are no ordinary graphs on paired t-sources.
- For B_T t slots, one slot for each t pair and one for a possible unmatched t-target, B_T<= (v+1)/2 and B_S+B_T<=(v+u+2)/2. These t bridge donors have NOT been selected yet.
Use the same clean groups as G17 for small bridges: all B_S groups and H are withheld from all subsequent allocation; the other members of each pair never use their partner's groups as ordinary sources.

## 2. Intermediate sparse reservation
When eta=1 put l=ceil((t+q)/2). The intermediate may use stars of weights at most l-1 on a t-donor, corresponding to the suffix on l labels. Let K={2,...,l-1} and P=l(l-1)/2-1. The subset sums of {2,...,m}, m>=3, include 0,P and every integer from 2 to P-2 (P=sum(2,...,m)). For m=3 the sums are 0,2,3,5; m=4 check gives 0,2,...,7,9. For m>=4 the intervals [2,P-2] and [m+3,P+m-1] after adding m+1 overlap or touch (P>=m+3), and the singleton sums m+1 and P give the same claim. Thus any 0<=r<=P can be filled from K, except r=1 or P-1, which are filled with 1 plus respectively 0 or P-2. Consequently H_s can be supplied using p=ceil(H_s/P) distinct groups, selecting all K on each full block and an appropriate subset on at most one final block. NO unit stars are used except at most one in the final block. If eta=0 set p=0.
All p donors are outside B_S and H. Their existence follows from the inequalities below. q<=t-2, l(l-1)>=q(t-1), d+1<=t<=l(l-1)/2, P>=l(l-1)/4. Hence
p <= 2[q(L-2t+q+1)+d+1]/[l(l-1)]+1
  <= 2(L-t-1)/(t-1)+2 = (2L-4)/(t-1) <= 2L/(t-1).
(If H_s=0 the conclusion holds trivially.)

## 3. Availability of donors and Hall
Let M=v-B_S-h-p, the groups outside the small reserved donors, H, and p intermediate donors. This is a count before assignment. Using eta,h<=1,
M-u >= c-(5/2)u-3-p
 >= c(1-5t/(2L))-3-p
 >= 3L/16-9/4-p
 >= (3/16-2/(t-1))L-9/4 > 1,
where c>=L/2+2, L>=4t and t>=22. Similarly
M-B_T >= c/2-u-3-p
 >= c(1/2-t/L)-3-p
 >= L/8-5/2-p
 >= (1/8-2/(t-1))L-5/2 > -1.
In the last two inequalities the coefficients are positive and using L>=4t+(t-1)/2 the minima of the lower bounds occur at t=22,L=99. In particular M>=u+1 and (by integrality) M>=B_T; the p intermediate donors can therefore be reserved first.
Select B_T distinct donors within these M groups. Each t slot bans at most its own two owner groups, and each donor is banned by at most one slot, because the t slots partition the t targets except H. Single slots have at least B_T-2>=1 allowed donors; any subset containing at least two slots has ALL B_T donors in its union of allowed neighbors. Hall matches every slot to a distinct donor. Reserve weight d for pair slots, ceil(d/2) for a possible unmatched slot. Paired t-targets have no ordinary tests, their partner groups and all shared labels are clean. The small bridges stay clean because the B_S donors and H never reenter the pool. The intermediate's ordinary stars come from suffixes of length at most l. All preloading bins are nonnegative, as in G17.

## 4. Aggregate smaller weights replace untouched groups
After all reservations the unassigned stars are on t-donors only. Let N_j count the remaining stars of weight j. We claim for every integer w>=1 (w<=t-1)
                 sum_{1<=j<w} j N_j >= u(w-1).             (P)
Case d>=3: each of the M originally full lists loses at most one weight. For pair slots the removed weight is d>=3; the list of remaining weights has all subset sums from 0 to its total, because it contains 1,2 and subsequent weights are at most 1 plus all previous weights' sum. For the possible unmatched slot discard its group in this lower bound, even if its removed weight is also >=3. Thus at least M-1>=u complete lists. For each list and each current weight w that lies in [1,t-1], strictly smaller weights sum to >=w-1: otherwise w is in the list and violates the complete-list condition, or w is the omitted weight >=3 and all weights 1,...,w-1 are present. This gives (P).

Case d=2: h=0. Pair bridges do not consume units; the unmatched slot and the intermediate reservation consume at most one unit each. N_1>=v-B_S-2>=c-3u/2-7/2 (B_S<=(u+1)/2). Then
N_1-2u >= c(1-7t/(2L))-7/2
 >= L/16+1/4-7/2 > 0
by L>=4t>=88. Every one of the M groups retains all stars j>=3. Therefore w=2 is immediate, and for w>=3 the left side of (P) is at least 2u+u sum_{j=3}^{w-1}j >= u(w-1). w=1 is vacuous.

Case d=1: N_1>=v-B_S-B_T-h-1, as each small reserved group, each t slot and H consumes at most one unit, and intermediate uses at most one. Hence
N_1-u >= (v-3u)/2-3.
Since v-3u>=c(1-4t/L)-1 >= (L-4t)/2-1 >= (t-1)/4-1,
we get N_1-u >= (t-1)/8-7/2 >-1 for t>=22, hence N_1>=u by integrality. All M groups retain every weight j>=2. This proves (P).

Now put the remaining stars in decreasing weight order into the u singleton bins, with their preloads deducted, and one exact waste bin. The latter has capacity (sigma-epsilon)/2>=0 by the exact budget and parity (G17). At insertion of a star w, all smaller stars remain unprocessed. The total vacant bin capacity is exactly the sum of remaining star weights, and so >=u(w-1)+w>(u+1)(w-1). Thus at least one of the u+1 bins can fit w. Continue to exhaustion; all real bins and the waste bin are filled exactly, no extra conservation assumptions. There is no self-route because the remaining donors are t-groups and these real recipients are singletons.

## 5. Geometric conclusion
The ordinary small-group graphs have active suffix lengths at most t (singletons) and l (intermediate), as required in G11. The pair types and scalar demands are unchanged from G17: ordinary-only small targets meet G11; unit shared small-small bridges meet G11+G2, mixed small/t bridges of odd d meet G16(ii)+(i); all t-t shared bridges meet G16(i); a possible unmatched t-target has an ordinary single star of >=d directed crosses. The clean conditions proved above are precisely those of G16; no overlapping bridge lemma is assumed. Each donor/star is assigned once. Consequently the actual perturbation and full nonzero minor argument of G17 step 5/G12 step 6 applies, including the integer-grid interpolation. Generic rank is at most R, and the standard dimension count gives at least R. QED relative to the fixed prior proofs.

## Scope
This extends G17's entire 1<=d<=t-1 interval from t>=128 to t>=22. G9 supplies d=0. No claim that all d up to 2floor(t^2/16) are covered below 128 by this lemma. No claim for t<22, d>=t outside other established domains, or strict H3 overall. Boundary c=L and the independent all-rank Gale/negative-transfer route are other workstreams. The replay checks integer allocations; is not a complete tensor-rank or Lean verification.
