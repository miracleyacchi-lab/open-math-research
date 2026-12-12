# Three-free obstruction with at most two split odd bases (2026-12-12)
Paper proof, NOT closure of original H2 or Erdős 1052. Base 6664f09c3fd8b4dddabebbfd0b95892ca218f935; ledger 4da1877cc86516cbc4585f06df4beef61c7c9e9b. Exact H2 and R2 hypotheses reread (R2 source f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6); PR169273 merged reduction only. Prior split-leaf-core-20261212, sparse-split-parity-20261212 and unsplit-one-arm-20261212 credited. Targeted archive review; no global priority claim.

Let n be UPN, so product over full components z=p^f of (1+1/z)=2. An odd base is split if at least two distinct successors supply it. Let R be any subset of repeated odd bases containing all split odd bases; s=sum_R 1/q, t=sum_{R minus 5}1/q. Then 3 divides n if any of:
1. neither 5 nor 7 in R and s<=1/5;
2. 7 in R and s<=1/4;
3. 5 in R and t<=1/23;
4. |R|<=2.
In particular s<=1/5 suffices and any 3-free UPN has at least three split odd bases. No bound on number or exponents of nonsplit components, depth, leaf count or exceptions. Unlike the prior s<=1/5 theorem giving an exponent-one 3 OR 7, this forces 3 to divide n, not necessarily with exponent one.

## Forest and pure cap
Assume 3 absent. From product(z+1)=2n each component is 1 mod3. UPN even (otherwise v2 forces a single odd component with abundance <2), a=v2(n) even. There are at most a+1 odd components by v2 balance. Each label is 1 mod6 and >=7. For a=2,4,6 abundance <=(1+2^-a)prod_{i=1}^{a+1}(6i+2)/(6i+1)<2; hence a>=8.

Outside R each odd component divides the successor of its sole supplier. The induced forest has increasing child-to-parent edges y=mx-1, m even, m=2 mod3, so m=2 or >=8. Choosing one child at every nonleaf partitions into disjoint ascending paths from actual leaves. Path abundance <=(x+1)/(x-1) from start x by backwards induction on (1+1/x)(y+1)/(y-1)<=(x+1)/(x-1). All component bases distinct. Leaf x+1=2^h u, u R-smooth, h odd if u=1 mod3, even otherwise. Each (h,u) labels at most one leaf.

Pure u=1 => h odd>=3. Let P=prod_{j=1}^8 (1-4^-j)^(-1)/(1-1/(3*4^8)), a pure cap including all integer labels, using prod(1-x_i)>=1-sum x_i for the omitted tail. From 7 the next vertex is 13 or >=55. After 13 it is 25 or >=103; after 25 the candidate49 repeats base7 so next>=199. Hence cap C7=(8/7)(14/13)(26/25)(200/198); if 5 in R, 25 forbidden, cap C7h=64/51. All alternatives and shorter paths are smaller. If 7 in R, leaf7 absent. From127 candidate253=11*23 is not a prime power, so cap C127=(128/127)(1016/1014). Put Pr=P*C7/(4/3)*C127/(64/63), P5=P*C7h/(4/3)*C127/(64/63), P57=P*(3/4)*C127/(64/63). Replacement caps >=1 also cover absent paths.

## Mixed cap
For M_R the mixed grid product over compatible h,u>1 of (1-2^(1-h)/u)^(-1), ignoring signs by replacing even h with h-1 gives log M_R <=sum_{k>=1} E_k/[k(1-4^-k)], E_k=prod_R(1-q^-k)^(-1)-1. Nonnegative series permit rearrangement. Hub abundance <=1+s^2 for s<=1 by induction on (1+x²)(1+y²)<=1+(x+y)² when xy<=2; also log hub abundance<=m*s if all q^-1<=m. Multiply pure, mixed, hub and (1+2^-a) factors.

Neither5 nor7: m=1/11,s0=1/5,c=241/240. log(1+E_k)<=s0*m^(k-1)*(1+m^k/[2(1-m^k)]) by log-series bound. At k=1 <=21/100, at k>=2 <=c*s0*m^(k-1). Let U(x)=1+x+x²/[2(1-x/3)]>=exp(x) for 0<=x<3 by factorial bound. Using exp(x)-1<=x/(1-x) for k>=2 yields log M_R<=L=(4/3)(U(21/100)-1)+(8/15)c*s0*m/[(1-m)(1-c*s0*m)]. Cap (257/256)*Pr*U(L+m*s0)<2.

7 in R: s0=1/4. E_k<=s0^k/(1-s0^k) since prod(1-q^-k)>=1-s0^k. M_R <= prod_{j>=0,w>=1}(1-4^-j*s0^w)^(-1). Rectangle j=0..7,w=1..8 and omitted sum T=(4/3)*s0/(1-s0)-sum_rect(4^-j*s0^w). Cap (257/256)*P*(3/4)*(1+s0²)*prod_rect(1-x)^(-1)/(1-T)<2.

5 in R: for u=5^w,w>=1 parity gives total x sum (2/3)*(5/24)+(4/3)*(1/24)=7/36, mixed cap36/29. Additional mixed u=5^w v,w>=0,v>1 (R minus5)-smooth: total x<= (5/2)*t/(1-t) by geometric/Euler bound, including both parities. Cap (257/256)*P5*(36/29)*(26/25)*(1+t²)/(1-(5/2)*t/(1-t))<2 at t<=1/23. Here 25 excluded even when 5 is a nonsplit repeated base chosen in R.

## All pairs
Without5, |R|<=2 implies if 7 present s<=1/7+1/11<1/4, else s<=1/11+1/13<1/5. With5 singleton already covered. Pair {5,q}: q=7 or q>=11. Mixed grid termwise decreases in q within each residue mod3 (parity of h stays fixed). Thus sufficient q=7,11,13; for larger negative class use11, positive class use13. Pure cap P57 for7 and P5 otherwise. For each q model let u=5^w q^v,w,v>=0,w+v>0; h0=1 if u=1 mod3, else2. Rectangle w,v=0..5,j=0..5 with x=2^(1-h0-2j)/u. A=(1-1/5)^(-1)(1-1/q)^(-1)-1; B=(1+1/5)^(-1)(1-chi(q)/q)^(-1)-1 where chi(q)=+1 or -1 mod3. Full x sum A+B/3 (weights4/3 vs2/3). Omitted T=A+B/3-sum_rect x. Multiply prod_rect(1-x)^(-1)/(1-T) by pure cap, hub (26/25)(1+q^-2) and 257/256. Three strict rational comparisons <2 prove theorem. No restriction on size of q or components.

## Status
Local Fraction and independent reduced integer-pair checks each executed twice with identical output per method; independent uses different truncations, Taylor bound and parity decomposition. Nine strict inequalities in each. Local full manuscript SHA256 148a3071b41d51263c51be6eb681e0f088d652a2ab3a66562c3116af0fcce052; primary script 621bbc1a514c5fa9660f381c5ee4cb46e93f5eda5bc390e34000294faf4f24d2; independent f7e13232f12c8594965325770f668c0f505d883e862539151cea2781e84c2215. This shared compact proof is not byte-identical to local manuscript; compact exact replay included. No external numerical theorem needed (Frei's known lower bounds on 3-free UPN cited for context at https://oeis.org/A002827). In single-five H2, 3|n was already known; neither parity excluded, no new absolute bound on a,L,K. Both R2 children, H2 and root remain open. No Lean/kernel/official checker/submission, no lease change, comprehensive priority/tree audit incomplete.
