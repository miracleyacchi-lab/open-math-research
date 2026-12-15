# G60-R — anchored double-centre packets: all integral ratios and all reduced denominators three

2026-12-15 JST. M: unrestricted proof in the stated ratio families, with C: five rigorously bounded finite cut cases. No full unrestricted H3 claim.

## 1. Statement and exact arithmetic

Let 4<=a<=b<c<(a-1)(b-1), L=a+b-2, c>L, R=ceil(abc/(L+c)), E=ab-R. Then H3 holds if the reduced denominator of R/c is 1, 2, or 3. Denominator 2 was proved by G59-R. This theorem closes the remaining integer branch (c odd, a<3R/c, low surplus), and denominator 3 even when its reduced numerator exceeds a.

Write rho=R/c. G59-R gives 1<rho<a/2, R>ab/2, 0<=rho L-E<2. The only new local problem is a width-three third-factor block with T=3rho an integer and a<T<3a/2. Global blocks of width two or three and respectively 2rho or 3rho centres are assigned by consecutive runs in the cyclic list 0,...,a-1, repeated, as in G59-R/I. Their total number of centres is R; the per-axis load M_h is floor/ceil(R/a), K_h=b-M_h floor/ceil(E/a). For width three and T>a, every axis owns one centre, and a consecutive set of d=T-a axes owns a second. Denote this double set by D and the single set S; l=|S|=2a-T, d+l=a. We have
    rho=T/3, k=a-2rho>0, d=rho-k>=1, l=rho+2k>=3,
    T>=5, a=2rho+k, s=TL-3E in {0,1,2,3,4,5}.
The letter k here need not be integral; d,l,T,a are integral. Since c>=L+1, R>=rho(L+1); hence ab>=2rho L+rho-s/3 and
    k b >= 2rho(a-2)+rho-s/3.                    (1)
In particular b>2a: the RHS minus 2ak is 2ad-3rho-s/3>rho-s/3>=0 (a>2rho, d>=1, rho>=5/3, s<=5). So b>=2a+1. From E=rho L-s/3>=rho(3a-1)-s/3>=a(T-1) (because a>2rho>=rho+s/3), we obtain K_h>=T-1. Also M_h>=floor(b/2)>=a. All centres fit.

## 2. Actual normalized packet lemma (arbitrary centre multiplicities)

Use the G58-R §1 normalization. The raw point factors are x_hi=e_h+lambda V_hi, y_hi, z_hi. For fixed third block, let t_h centres at source h have independent generic marks. After radial C-arms and centre B-arms are removed, the rows are ordinary P_g y_hi tensor Q_g z_hi at each g!=h and genuine difference rows
   sum_{g!=h}(V_hj,g-V_hi,g) P_g y_hj tensor Q_g z_hi, j!=i.
Here Q_g is quotient by that receiver's own t_g marks, P_g by its global M_g owner span. Given any prescribed anchor g(h)!=h with v-t_g>=t_h, choose centre velocities V_hi=alpha_i e_{g(h)} with pairwise distinct alpha_i. For j another centre, the internal difference gives precisely the cross mark z_hi on y_hj at the anchor, times a nonzero scalar. Together with that centre label's ordinary row there, the t_h internal/ordinary rows for each centre label give a full t_h-dimensional packet at the anchor. Thus the t_h(t_h-1) internal differences are not wasted. Each external label j may be routed as a full t_h-row packet to any g_j!=h by V_hj=epsilon^(-1)e_{g_j}; multiply all its difference rows by epsilon and let epsilon tend to zero. The internal and ordinary rows are unscaled. This gives pure external packet rows in the limit while preserving the internal packets. Unused external labels can be ignored. The double limit is legitimate: if the resulting pure-target limit matrix has full column rank, a nonzero minor survives for a nonzero epsilon; for fixed such velocities the G58 lambda limit lifts to the actual full tangent rank. This is not a choice of independent fictitious velocities for each centre. For a source with one centre there is no internal pair and the centre velocity can be zero. Local rank-open witnesses may differ between blocks; their inverse images intersect in the common affine raw parameter space as in G58/G59. Generic third marks are chosen with every v distinct marks independent.

In the new width-three block, choose one distinct single receiver as anchor for each double source (possible since d<l). A double source has two centres and their two ordinary labels become two full 2-dimensional lanes at its anchor by adding the internal swaps. All external labels from double sources will be routed as 2-packets to single receivers only. External labels from single sources are routed individually to any other receiver. At a single receiver g, let q_g in {0,1} count its anchor, p_g count external double packets, and m_g=p_g+q_g. At g reserve p_g+2q_g full lanes (ordinary labels at the anchor count as 2 in addition to the external packets). There are K'_g-q_g leftover lanes, K'_g=K_g-m_g. A single receiver has v-t_g=2; after subtracting these lanes and the remaining T-1-2q_g ordinary rows its demand for individual single-source labels is
    F_g=2K'_g-(T-1), capacity from each eligible single h: C_g=K'_g-q_g-1.
A double receiver g has v-t_g=1; keep all T-2 ordinary rows, so
    F_g=K_g-(T-2), C_g=K_g-1.
There are no self edges h=g. In either case a single donor h has supply S_h=M_h-1.

Why these are true receiver ranks: at a single receiver choose projected second factors of each double packet (external or anchor ordinary/internal) to occupy a separate lane, giving two independent projected third marks. The remaining individual ordinary and allocated single labels have multiplicity at most K'_g-q_g per third mark (cap C_g reserves one ordinary row of each single source; other ordinary labels each have their own mark). Their total count exactly equals twice the remaining lanes. Group by mark and distribute in consecutive cyclic slots among those lanes as in G59-R §2; each lane gets two different marks, which are independent in the quotient of dimension two. Double receivers have only individual rows and each gets K_g distinct raw labels with nonzero projected third marks. Any one receiver's chosen projected y's can be realized freely with W_g chosen independently, and the generic radial dimensions and receiver ranks are nonempty open conditions. Their intersection gives simultaneous full rank. This argument does not require any fixed choice of W_h to work for all receiver specializations. In particular all tensor rows used in the proof are actual ordinary or difference-derivative rows.

## 3. Construct and balance the packet destinations

Let
    B=E-d(b-1)=sum_{g in S}K_g - sum_{h in D}(M_h-1)
      =k b+rho(a-2)+d-s/3.
Choose K'_g (g in S) as floor/ceil(B/l), summing to B. By (1),
    B >= 3rho(a-2)+rho+d-2s/3,
    B-l(T-2) >= 3rho(d-1)+k+l-2s/3 >=0
(using k>=1/3, l>=3, s<=5). Thus every K'_g>=T-2 and both residual deficits are nonnegative.

Let P_eff=sum_D (M_h-1). Since M_h>=a, P_eff>=d(a-1)>=d*l. Therefore K'_max<=max_{g in S} K_g-d, and since the K_g are balanced, m_g=K_g-K'_g>=0 (>=1 if d>=2). If d=1, their sum is P_eff>0, hence a receiver with m_g>=1 exists. Assign the d anchors to distinct receivers where m_g>=1, setting q_g=1 there, otherwise 0. Put p_g=m_g-q_g. Then all p_g are nonnegative and sum to sum_D(M_h-2). Each of the external labels from any double source can be sent to any single receiver, so allocate exactly p_g packets to g. These choices are valid independently of the eventual single-source flow.

The remaining total single capacity minus demand is exactly s, even though the block may not be perfect:
    sum_{h in S}(M_h-1)-sum_g F_g = TL-3E=s.
This follows either by substituting B or counting the ordinary, internal and external rows. No negative demand is clipped; all internal swaps were kept. All C_g are nonnegative since K'_g>=T-2>=3.

## 4. Every single-source flow cut

For H subset S, x=|H|, the required cut is
    sum_g [ F_g-(x-1_{g in H}) C_g ]_+ <= sum_{h in S\H}(M_h-1).     (F3)
The empty cut follows from total slack. For x>=3 every deficit is zero: a single receiver has at least two eligible members and 2C_g>=F_g since T>=5, q_g<=1; a double receiver has at least one member and C_g>=F_g. This leaves only x=1 and 2.

### 4a. Singleton cuts

Let H={h}. Double deficits vanish. The singleton residual is exactly
    B+K'_h-l(T-2)-1+d-q_h,
because for g in S outside H its residual is K'_g-T+q_g+2>=0 and for g=h it is F_h. Using K'_h<=B/l+1, Kmax<=ceil(b/2) by R>ab/2, and s>=0, the RHS minus this residual is at least A*b+C where
    A=(l-1)/2-k(1+1/l)=(rho-1)/2-k/l,
    C=l(3rho-2)-3(l-1)/2-d-(1+1/l)(rho(a-2)+d).
Indeed RHS >=(l-1)(b-3)/2 and residual <=(1+1/l)B-l(T-2)+d. We have A>0: k/l<1/3 since k<rho, and rho>=5/3. As b>2a, it suffices to show 2a*A+C>=0. Multiplying by 2l gives the exact expression
  (24rho-28) k^2 +(24rho^2-44rho+8)k +rho(6rho^2-15rho+5).
For T>=7, rho>=7/3, all coefficients are positive (the quadratic polynomials in rho are increasing beyond 7/3 and positive there). The two remaining cases T=5,a=4 and T=6,a=5 give 2a*A+C=1/9 and 17/4 respectively. Thus all singleton cuts hold.

### 4b. Two-member cuts

Let x=2. Only the two members' own receivers can have a residual; it is at most Kmax-T+3 for each. If l>=4, remaining supply >=2(b-Kmax-1), enough since b-2Kmax+T-4>=-1+5-4=0.

If l=3, then a<6 by T<3a/2; exactly (a,T)=(4,5) or (5,7). Use the stronger K'_max<= (B+2)/3, Kmax<=E/a+(a-1)/a. The RHS minus the residual is at least
    (1-rho/a-2k/3)b
      -rho(a-2)/a-(a-1)/a-1
      -(2/3)(rho(a-2)+d+2)+2T-6
where we used s>=0. At (5,7) this is (14b-114)/45, positive for b>10. At (4,5) it is (5b-101)/36, nonnegative for b>=21.

Only (a,T)=(4,5), b<=20 remain. This is a genuine global width-three ratio R/c=5/3, hence c divisible by 3. Exhaustively enumerate b=4..20 and multiples of 3 with b+2<c<3(b-1); recompute R and require 3R=5c. This yields exactly (4,12,15),(4,14,18),(4,16,21),(4,18,24),(4,20,27). The integer code check.py reconstructs every cyclic block, builds the stated balanced K' and distinct anchors, and checks all 8 subsets of the three single donors. All 35 blocks and 280 cuts pass. No parameter search beyond a proved finite exception, and no numerical tensor rank is required by the theorem.

By max-flow integrality each block's required flow exists. Section 2 realizes its full genuine tangent rank.

## 5. Global conclusions

- Reduced denominator three: c divisible by 3, use width-three blocks each with T=3R/c distinct or double centres assigned cyclically. If T<=a use G59-R; otherwise use this theorem. All possible parameters are covered.
- Integer ratio rho=N: for c even use width-two blocks by G59-R-I. For c odd use one width-three block and (c-3)/2 width-two blocks. The width-three run has T=3N, so either T<=a and G59-R-I applies or a<T<3a/2 and this proof applies. Width-two runs have 2N<a. All runs fit the global balanced M_h from a single cyclic list. The local width-three finite exception T=5 is nonintegral and never affects integer ratios. Thus every integer ratio in c>L is covered even at zero slack and odd c, no a>=3N assumption.
- Denominator two is G59-R. No fixed upper bound on a,b,c or the integer part of the ratio. All actual tangent block opens intersect and the G58/G59 polynomial minor/grid argument yields the original H3, not just a rank in a quotient.

## 6. Limits and general reusable construction

This does not prove all higher reduced denominators. Section 2 works at arbitrary centre multiplicities provided an anchor has enough quotient dimension; the remaining task is to pack packets of t_h rows per external label and t_h centre packets at anchors into quotient lanes, preserving every ordinary row or accounting for losses in the exact budget. For width three with t in {1,2}, the max-flow formulation solves that task. With larger v the quotient lane may need several external packets of distinct sizes/owners; the above single-source flow is not automatically sufficient. This is not an exclusion of all non-contained Gale obstructions or a Lean proof. Existing results retained.

Dependencies: G58-R actual normalization (c65e607c9a786c778773937072489519123bf72c); G59-R and G59-R-I (3f1cefdbae8fcaaf8eb7d636e56b7bb58f1d4fd7). Friedland, On the generic and typical ranks of 3-tensors, arXiv:0805.3777, LAA 436 (2012), conjecture 5.1.
