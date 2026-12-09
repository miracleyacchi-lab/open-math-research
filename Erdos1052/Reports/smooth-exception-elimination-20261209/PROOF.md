# Elimination of the binary smooth-core charge-one exception (2026-12-09)

Status M/C/O: paper proof plus executed exact finite arithmetic checks, original H2 OPEN. Start ledger 383dde162b32362131f55fc61b2cbd9af5e3dbfa, 5349 lines fetched; targeted comparison, not archive-wide independent reproof or worldwide priority claim. Previous scaled-two-leaf-packets-20261209, rank-local-packet-gap-20261209 and relative-packet-count-20261209 treated a smooth normalized core exception T=5/4. This report eliminates that exception completely for nonbase packets, not just selected congruences or single-path forests. The signed transport and normalization are inherited from refined-binary-divisor-parity-20261205 section 4 and primitive-signed-charge-20261204 sections 2,4,5 (the latter used odd-e restrictions and separate small-charge estimates). New argument couples the two signed halves with total charge exactly one, including even-e and all minimum prime cases. Exact E suffices.

## 1. Setting and theorem

E: (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p, positive a,e, distinct ordinary primes P outside {2,5}. By ordinary valuations every ordinary prime has exactly one supplier (source or row); complete ordinary descendant forests of disjoint source factors have disjoint labels. Write a=b*u with b dyadic and u odd, Q_d=Phi_(2d)(2^b), S_d its complete forest, c_d=v5(Q_d)+sum_{p in S_d}v5(p+1), H_d=sum v2(p+1), F_d=prod(1+1/p). Then Q_d F_d=2^H_d 5^c_d, F(P)<2. Put D=b phi(d), f=Q_d/2^D, T=fF_d=2^j5^c_d.

THEOREM: if a=2u, d>1 is a squarefree divisor of u of positive even radical rank, then c_d!=1. This holds without the extra H2 filters, bounds on a,e,X or bounds on forest size, leaves, degree, depth or radical rank.

Assume c_d=1 and let q=min prime divisor of d, y=4^(-q). The normalized Mobius product is f=prod_{v|d}(1+4^(-v))^mu(d/v). Its leading factors at v=1,q are (5/4)/(1+y). Every remaining index is odd and >=q+2, so the sum of 4^(-v) over them is <=y/15. A signed product with sum of nonnegative t_i bounded by S<1 is in [1-S,1/(1-S)], by comparing factors 1+t_i and inverses to 1-t_i and its inverse. Thus
    (5/4)(1-y/15)/(1+y) <= f <= (5/4)/((1+y)(1-y/15)).
For y<=1/64 these give 5/8<f<5/4. Since 1<=F_d<2 and c_d=1, the only lattice value T=2^j*5 in (5/8,5/2) is 5/4. Consequently
    F_d=(5/4)/f,  (1+y)(1-y/15)<=F_d<=(1+y)/(1-y/15).
The assumed charge-one packet is exactly the earlier smooth exception.

## 2. Signed factor elimination for q>=5

For odd v let A_v^(eps)=2^v+eps*2^((v+1)/2)+1, eps in {-1,+1}, and chi(v)=+1 on 1,7 mod8 and -1 on 3,5 mod8. Superscripts here denote signs, not exponents. The two A_v factors are positive coprime odd integers (difference a power of2), product 4^v+1. For odd r, A_v^(eps) divides A_(vr)^(eps chi(r)): set U=2^v,V=2^((v+1)/2), use U^2=-1, eps V=-(U+1) modulo A_v^(eps), and substitute r=1,3,5,7 mod8. Also chi is multiplicative.

Define Q_eps=prod_{v|d} (A_v^(eps chi(v)))^mu(d/v). Each v-factor divides the corresponding A_d^(eps chi(d)); thus every prime appears in at most one signed product. Their product is Q_d, an integer. This proves each Q_eps is a positive integer (even if formal products contain denominators), and they are coprime. Their ordinary forests partition S_d by unique supply. With F_eps, c_eps, H_eps denoting their abundance, cross charge and dyadic charge (including the direct v5(Q_eps) in c_eps), we have c_++c_-=1, F_+F_-=F_d. Put f_eps=Q_eps/2^phi(d), T_eps=f_eps F_eps=2^(H_eps-phi(d))5^c_eps. Then T_+T_-=5/4.

Because d squarefree and mu(d)=+1, the v=1 factors give
    f_-=(1/2) E_-,  f_+=(5/2) E_+,
where E_eps is the product of normalized signed factors at v>1 and their inverses. For v>=3 write x_v=2^(-(v-1)/2). Each normalized A factor equals 1+sign*x_v+x_v^2/2, and both it and its reciprocal lie in [1-x_v,1/(1-x_v)]. Therefore any tail with sum x_v<=S is in [1-S,1/(1-S)].

If q>=7, total sum over v>1 dividing d is <=3/16: for q=7 the index9 is absent, giving at most (3/2)x_q=3/16, and for q>=11 the unrestricted odd-index sum is <=2x_q<=1/16. Hence f_->=13/32>5/16 and f_-<=8/13. The earlier full forest cap gives F_d<65/64. Thus
    5/16<T_-<=f_- F_d<5/8.
Since c_-=0 or 1, the only possible lattice point is T_-=1/2, forcing T_+=5/2. In particular both E_eps<=1, since F_eps>=1.

But the v=q Mobius exponent is -1. Select eps=-chi(q), so its leading signed factor is the inverse of 1-x+x^2/2, x=x_q. Since q>=5, neither 3 nor a multiple of3 divides d. One of q+2,q+4 is divisible by3 and missing; after q the sum of all x_v is <=3x/4. Consequently the corresponding
    E_eps >= (1-3x/4)/(1-x+x^2/2)>1,
using x<=1/4 and x/4>x^2/2. Contradiction.

For q=5, chi(5)=-1, x=1/4, and the v=q factor in E_- is (1+x+x^2/2)^(-1)=32/41. Later sum <=3x/4=3/16. Thus
    5/16 < 13/41 <= f_- <= (1/2)*32/41*16/13.
With y=1/1024, T_-<=f_-F_d<=96000/199667<1/2. There is no lattice value 2^j or 5*2^j strictly between 5/16 and 1/2. Contradiction.

## 3. The remaining q=3 case, with unrestricted branching

If 3 and 5 both divide u, then the distinct ordinary roots 13 and 41 divide 2^a+1 since 2^6+1=5*13 and 2^10+1=25*41 divide 2^a+1 by odd quotients. Both 13+1 and 41+1 are divisible by 7, contradicting unique supply. Thus 5 does not divide d when q=3. All nontrivial divisors other than 3 are >=7. Their sum of 4^(-v) is at most 1/15360. Therefore
    L0=(65/64)(1-1/15360)=199667/196608
        <= F_d <= U0=(65/64)/(1-1/15360)=15600/15359.
Every vertex p has p>=1/(U0-1)=15359/241>63. In particular no 3 occurs and every ordinary vertex is 1 mod3, by closure. Effective ascending-path multipliers M=(parent+1)/child are even and 2 mod3, so M=2 or M>=8.

Partition the forest into leaf-started paths by choosing one child at each internal vertex. For each path starting at lambda, its abundance is <=(lambda+1)/(lambda-1), by telescoping using each subsequent prime >=2p-1. If its first multiplier is >=M, the sharper bound is (lambda+1)/(lambda-2/M); it also bounds a path with no continuation. If first exact multiplier M1 gives p1=M1*lambda-1 and next multiplier>=M2, then the full path factor is <=M1*(lambda+1)/(p1-2/M2), also valid on termination after first edge. These bounds allow arbitrary side children.

Since c_d=1, leaves lambda=2^h*5^w-1 have w=0 or1, with at most one mixed leaf. Pure leaves have h an odd prime >=7. Apart from 127 all pure leaves have h>=13 (h=11 gives 2047=23*89). Their total path weight sum 2/(lambda+1) is <=sum_{h>=13, h odd}2^(1-h)=1/3072, so their combined path abundance <=3072/3071. Mixed leaf h is even by mod3; h=2 is below63, h=4 gives79, h=6 gives319=11*29, others >=1279.

Case 79 absent: a 127-path cannot have first multiplier2 (253=11*23), so its bound is 512/507 (also bounds absence of the path). Any mixed leaf >=1279 contributes <=640/639. Therefore F_d <= (512/507)*(3072/3071)*(640/639) < L0. Contradiction.

Case 79 present: 127 cannot coexist, since (80/79)*(128/127)>U0. A first multiplier2 on the 79 path is impossible, since its two factors would give 160/157>U0. The one five charge is already spent at leaf79; therefore all higher multipliers are 5-free. If no first multiplier8 occurs, the first multiplier is >=32 or the path terminates: with no siblings a pure multiplier is a power of2 with odd height, and a sibling is >63. This gives bound (1280/1263)*(3072/3071)<L0 for the full forest. If first multiplier8 occurs, the next prime is631. A subsequent multiplier2 gives composite1261=13*97, hence next multiplier>=8 or termination. The 79 path factor is <=2560/2523, so F_d<=(2560/2523)*(3072/3071)<L0. Contradiction. All comparisons are exact rational and checked. No cap on path length or number of high leaves. This completes the theorem in every q case.

## 4. Corollaries

(a) All a=2u actual E: at most THREE nonbase packets have c_d=1, independent of rank and total X. For m=2d/rad(d)>=6 (nonsquarefree), the normalized Mobius product f is in [1-S,1/(1-S)], S<= (1/64)/(1-1/4096). Since 5/8<f<5/4, T=5/4 at c=1, and F>6/5. For m=2 and odd radical rank, f=(4/5) times a signed tail with sum<=1/60, so 5/8<f<=48/59, T=5/4 and F>=295/192>6/5. Even radical m=2 nonbase excluded by main theorem. Four disjoint forests with F>6/5 contradict F(P)<2. Base Q_1=5 has c=1. If C counts all positive binary packets, X>=2C-4 (explicit bound, not an improvement over every earlier asymptotic result).

(b) Remove the smooth exception from the previous two bounded-rank theorems. In rank-local-packet-gap-20261209 the only equality with a smooth core for positive c in the stopping procedure was beta=2,m=2,P=1,eps=+1,T=5/4, where d>1 is squarefree even radical. The main theorem rules it out; d=1 is already bounded. Thus the prior fixed-rank low-charge count 10(2K)^(2^s+2) needs NO additional 1+20 omega(u) term, with K=2^50(1+ceil(log2(L+2))). In scaled-two-leaf-packets-20261209 section2 the same elimination gives, for every fixed cross-charge cap L, radical rank s and cutoff B, effective N0,L0 such that ALL actual positive packets with bd>N0, 1<=c<=L, omega(d)<=s have in every path partition TWO distinct paths starting at leaves <=L0 and reaching >B. No scale-growing exception. Previous one-path gap and finite prefix recursion credited, not newly formalized. At bounded e, X<=e and inherited divisor-rank cap imply the witness pair lies in a genuinely fixed finite alphabet on every unbounded-index positive packet subsequence; bounded X finite attribution is still not proved.

(c) Rank-free high-minimum-prime count (both bases). For any L>=1 set K=2^50(1+ceil(log2(L+2))). For beta=2 or5, other base gamma, N=b*u, d>1|u, R=rad(d), m=b*d/R, positive cross charge c<=L (including direct gamma factor), impose min prime divisor q of d >2K. Then the number of all such packets in one actual E, even without a rank cap, is <=16K^4=O(log(L+2)^4).

Proof: normalized f=prod_{v|R}(1+beta^(-mv))^mu(R/v), 1/3<=f<=3, T=fF=beta^j gamma^c, |j|<=3L+3. As in prior rank-local-packet-gap, rational real Matveev (DOI10.1070/IM2000v064n06ABEH000314, explicit Theorem2.1 DOI10.1016/j.jnt.2020.05.005) gives |T-1|>2^-K and, for g=(beta^m+1)/beta^m and eps=mu(R), |T/g^eps-1|>2^(-Km) whenever unequal. Indeed bases beta,gamma,g have rational heights <=2,2,3m and B=4L+8; explicit three-base constant times (1+ln B) and heights divided by ln2 is <2^50*m*(1+ceil(log2(L+2))). For beta5 g always has an ordinary prime factor, as v2(5^m+1)=1. For beta2 the only smooth g occurs at m=2: 2^m+1=5^k implies m=2,k=1 (m>=3 mod8 forces k even and powers of2 differing by2 contradiction). Positive c permits equality only T=g=5/4, eps=+1, b=2,d squarefree even rank; now impossible. If m>K+5 use |f-1|<=2 beta^-m and T>=f to obtain F-1>2^(-K-3). Otherwise m<=2K, and the signed tail over odd indices >=q gives |f/g^eps-1|<=3 beta^(-mq)<2^(-Km)/2. Since T>=f, F-1>2^(-Km-3). Both imply F-1>2^(-H), H=2K^2+5. With leaf lambda+1=beta^h gamma^w, h>=0,0<=w<=L, sum of path excesses for all leaves >B0 is <8(L+1)/(B0+1) by geometric sums. Set B0=2^(H+5)(L+1); if all leaves exceed B0 the product bound contradicts F-1>2^-H. Hence each packet has a leaf with log2(lambda+1)<3K^2. There are at most (3K^2+1)^2<=16K^4 smooth pairs and disjointness proves the count. This is a local rank-independent count for large least exponent prime, not an upper bound on its value or the full exponent.

## 5. Verification and status

Actually executed standard-library Python check.py locally twice, byte-identical output. 776 groups: 520 signed transport, 202 normalized factor envelopes, 23 exact signed packet profiles, 16 envelope controls, 2 q=5 thresholds, 6 q=3 thresholds, 7 charge-one budget controls. Finite profiles need not be actual E solutions. Script SHA256 fca83817f2f24d54082de34c203a3bb69418a906b6df795de04ac78c79dcd2cd, stdout SHA256 4ac186103d96f3ffd42d079dabc208761bd2c1bd26fcf07f0a0d4ab5ead8c778. General Matveev and previous finite gap recursion are mathematical inputs, not tested by these finite controls. No new Lean/kernel or official checker, no official submission or old-fork/role changes. Public #1052 and FormalConjectures remain open on current retrieval. The outside working report's finite-box result is not a finiteness proof. Main residual fixed-e problem: unbounded ancestor orders for multiple fixed witness leaves; unbounded-transfer H2 also remains open. No completion percentage claimed.
