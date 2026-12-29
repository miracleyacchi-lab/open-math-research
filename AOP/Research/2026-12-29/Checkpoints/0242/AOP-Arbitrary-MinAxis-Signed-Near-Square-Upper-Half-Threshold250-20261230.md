# True upper-half floors in the near-square first-two aspect a≥250, a≤b<2a

30 December 2026 JST. New numerical/coverage synthesis, pending independent audit, no Lean, no format or Jacobian scan. For integer vector dimensions a≥250, a≤b<2a, 2b≤c<(a−1)(b−1), with L=a+b−2, r=floor(abc/(L+c)), E=ab−r, Q=E/L, x=E/b, the claim is actual rank r(L+c). Together with the separately written mid-/wide-aspect proofs this would give the entire c≥2b half for a≥250. It uses the genuinely signed actual canonical and partially-prescribed FOLDED proofs, not a logical floor from any prior ceiling.

Dependencies: canonical pairwise intersection SHA256 0ca015ab9b4a867a3b3ffc40f65d511fe80d09492e4926cf4be1bfa482cfaeb8 and rectangle envelope addendum 730225f7e3d562ada1a4099cc28a9c61a8f498462e4143cfe5ac68971d2d8f1a; signed s9 constant-ratio and s9…12 host improvement SHA256 ec4dc5cae7b931ccf2f123018aa500d44e2b27cb0ecfa831d8dc02c3be8cb7b3, a9c802dee6286985d18bb1587c8abf23d9b911890c302a5618230547aa06facd with actual template minimum clarification 459b53dc0fc505bb0df62caaf7665f723d91ff87b5c857acddd2cafda38cbb82; physical partial FOLDED V2 028a32897b1b9b235b05a8a044d6f83819140c1c892ade47711a76489c506619; actual fixed normal f≤31 both signs b53208209528310033f00728750e407fee0a5c8a8bdc8cb4998c6953c98df729. The support hypotheses and remembered physical quantities of these papers are not approximated here.

## 1. Exact canonical remainder, not a cuberoot heuristic

The strict rank support gates r>E, r−1≥c,r−1≤(a−1)(b−1), and 3s+1≤a on the canonical layer Φ(s)≤E<Φ(s+1), follow exactly as in the a400 upper-half note because c≥2b, a≥250, and Φ(a/3)−abL/(L+2b)≥a/12>1. Take F(s)=M_s s(s−1)+2s+1, with M_s=s−1 for 9≤s≤12, s−3 at s=13, s−4 at 14≤s≤a/5, and s−20 when s>a/5. The first four capacities are F(9)=595,F(10)=831,F(11)=1123,F(12)=1477, followed by F(13)=1587,F(14)=1849. These increase until the last piece, which is automatically >L here since s≥51, a<5s and (s−20)s(s−1)>30s²>25s²+5s>a²+a>L. That automatic piece uses the older signed s30 theorem as in the prior proof. Before it use the two canonical dependencies just cited. Thus both signs are covered at every s≥S where S is the minimum integer s≥9 with F(s)≥L. We have S≤ceil(L^(1/3))+2 by the earlier cuberoot product (or the already automatic piece), and S<(3a)^(1/3)+3<a/20 at a≥250 (test at 250 after dividing by a, then monotone).

In the residual s<S, use the **actual bound** E<Φ(S), not just P<S. Thus Q<S−S(S−1)/L<S and h=ceil x≤2S. We get b≥299,417,563,740,795 at S=10,11,12,13,14 respectively from the previous F and L≤2b−2. At S≥14 we may also use b>(S−5)(S−1)(S−2)/2, since the preceding s cannot already be in the automatic last piece.

## 2. Physical partial FOLDED admits all Q≥5

Start with q=ceil Q+3≤S+3, p=max(q,h+1), n=(p−1)b−E. The exact physical requirement is
  b≥q(h+1),  (a−p) floor((b−q(h+1))/h)≥n .
One may suffice by (a−p)(1−η)>h·n/b, η=[q(h+1)+h]/b, whenever this relaxed test is positive, but we use the integer capacity at the two tightest branches.

If p=q, h≤q−1, η≤(q²+q−1)/b≤.62. Check S9 using q≤12,b≥250 and S10…13 using the preceding explicit b bounds. At S≥14 the ratio (S²+7S+11)/[(S−5)(S−1)(S−2)/2] is <.435 and decreases by dividing numerator and cubic by S². Moreover a/q>a/[(3a)^(1/3)+6]>16. Thus (a−p)(1−η)>3h>h·n/b and the exact row requirement holds.

If p=h+1 then n/b=h−x<1. For S11…13 the same explicit lower b give η≤344/417,399/563,458/740 respectively. These strict row margins follow from a≥250,p≤2S+1. For S≥14 the ratio (2S²+9S+3)/[(S−5)(S−1)(S−2)/2]≤521/702<.75 decreases, and a>20S makes the relaxed row test plainly true.

At S9,b≥267 the bound η≤246/267 gives (a−p)(1−η)≥231(1−246/267)>18≥h. When b≤266 and h≤17, the exact capacity is at least two on every private row: b−q(h+1)≥250−216=34≥2h. If b≤266,h=18, then default q=12, p=19, b−q(h+1)≥22≥h. In the exceptional branch where the exact requirement fails, n>a−19, so x<18−231/266<17.132. It also has 17<x, hence 8.5<Q<17.132·266/514<8.87. Now choose q=11 instead, keeping p=19. Each private row has at least two slots because b−11·19≥41≥2h, and 2(a−19)>b>n.

At S10 and 313≤b≤458, even in the largest h=20 case b−q(h+1)≥40≥2h, and 2(a−p)≥458≥b>n. If b>458 use η≤293/459, which gives the relaxed result. At 299≤b≤312 with h≤19 there are at least two exact slots also (b−13·20≥39). Finally if 299≤b≤312,h=20, default q=13 if it is maximally restrictive (with lower q the test is only easier), and each private row has at least one exact slot. If the requirement fails, n>a−21 implies x<20−264/312<19.154 using L≥596 and b≤312, so a≥286. Since L≤622 and E<Φ(10), here 9.5<Q<10−90/622<9.86. Choose q=12 with the same p=21 instead; b−12·21≥47≥2h and 2(a−21)>b. These are only two possible reductions of q; no test of discrete formats is required. Every physical p≤a and b>2q−2 is immediate from these enclosures.

For default q, x/a<.097 from x≤2Q and Q<(3a)^(1/3)+3, hence U=L/(c−L)≤x/(a−2x)<.121. W_*≤a+x+1≤1.101a and c≥ab/Q−L, so W_*/c<1.22Q/b and W_*/(c−W_*)<1.277Q/b. Here Q/b≤.036 and Q²/b<.335: check S9…13 with the above literal lower b, then S≥14 by the decreasing cubic ratios. Thus C_s=C₀, the inside argument exceeds Q by ≤1.25·1.121+1.277·.335<1.83. The multiplier increases this by at most
  (Q+3)(Q+1.83)/(b−2(Q+3)) < .576 .
This too is checked at S9…13 using the explicit lower b (largest is S9) and then by dividing the large-S expression with lower cubic b by S². Therefore C_*−Q<2.406<3≤q−Q.

For the two reduced q cases direct tighter bounds leave the required strict scalar margin; here is the full arithmetic. At q=11, b≥250,a≥250, 8.5<Q<8.87,x<17.132,W_*=a+15, so C₀−Q<1.224, W_*/(c−W_*)<1.188Q/b, inside extra <.332 and multiplier increment <10(8.87+1.224+.332)/(250−20)<.454. Thus C_*−Q<2.010<2.13<q−Q. In the other case q=12,b≥299,a≥286,9.5<Q<9.86,x<19.154,W_*=a+17, the same ratio <1.186Q/b, C₀−Q<1.206, inside extra <.347, and multiplier extra <11(9.86+1.206+.347)/(299−22)<.454. Thus C_*−Q<2.007<2.14<q−Q. The inside ratio bounds follow directly by dividing a+b geometric inequality c≥ab/Q−L through and using (1+(W_*−a)/a)Q/b over 1−x/a−(1+(W_*−a)/a)Q/b. Both genuine lower row requirements and scalar ones have therefore been checked at the same q in each case.

## 3. Small Q and actual normal endpoint

For 5/4≤Q<5 choose q=ceil Q+8≤13, h≤10, p=q. Here η≤153/250=.612, n/b≤8, so (a−p)(1−η)≥237·.388>80≥h·n/b. We have U≤x/(a−2x)<10/230<1/18 and c≥aL/(3Q); with W_*≤a+10 this gives W_*/c<.063, W_*/(c−W_*)<4Q/b. The inside extra over Q+95/18 is <.32, and the outer factor adds <12(5+95/18+.32)/(250−24)<.563. If needed C₁ excess <5/18+2. This is below the chosen q excess minimum eight.

At 1<Q<5/4 use the unchanged exact near-aspect endpoint FOLDED choices for β=b/a∈[1,1.5),[1.5,5/3),[5/3,2), with κ=1/8,1/7,1/5, k=floor κa, h≤3,3,2 and thresholds u=Q−1≥11/a,9/a,6.5/a respectively. The three old multipliers 7/6,19/17,22/19 apply. At a=250 and each lower β evaluate (1−κ)(1−κ(h+1)/β−h/(250β))>hκ. For the scalar bound U≤2.55/a and W₀/(c−W₀)<1.63/b: use x≤1.25(2−2/a), so aU≤(2.5−2.5/a)/(1−5/a+5/a²)<2.55; also c≥(.8a−2)b, W₀≤1.2a. For each d₀=11,9,6.5 the old scalar upper multiplier·[a/d₀+2.25+2.55/d₀+3/a] is <κa−1 at a250, thereafter increasing margin because multiplier/d₀<κ. It covers both C₀ and C_b. Otherwise the exact f=uL is <27.5,24,19.5 respectively. All these integer budgets are covered by the genuine f≤31 theorem, including when L<f(f−1). This completes the upper half in the remaining aspect, with no additional geometric computation.

No assumption has been made about the late-below-2b early strip or about a<250. All accepted a400 proofs remain untouched. The new exact choices retain the physical partial-FOLDED pivot and source counts, not independently generated normals.
