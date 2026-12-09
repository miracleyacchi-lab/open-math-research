# Rank-sensitive local packet charge and composite-index logarithmic packing (2026-12-09)

Status M/C/O: mathematical partial proof using Matveev, exact finite regression, original H2 OPEN. Start ledger faa89f676e18ce930d749e86d4b5a10c15bd67ca, 5335 lines, full content retrieved and relevant sections compared. Exact E with all original H2 filters retained; new lemma in fact needs only E. Prior auxiliary-prime-local-charge-20261205/PROOF.md (blob b51ac23e6467218860d30ed24e61c018350188e3) gives tau(u),tau(v)=O_epsilon(log(X+2)^(2+epsilon)) and O(log(L+2)^4) low-charge prime-power layers; these are PAPER results, not freshly kernel checked. Correction: previous global power bounds in relative-packet-count-20261209 are weaker than that older global polylog result. Their distinct local low-charge count remains relevant. No claim of archive-wide independent reproof or worldwide novelty. The new theorem treats arbitrary fixed radical rank with no bound on other packet charges or on host radical rank.

## Setting and theorem

E: (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod P, a,e positive, P distinct odd primes outside {2,5}. For either (beta,gamma,N)=(2,5,a) or (5,2,e), let N=b*u, b dyadic, u odd. For each d|u, Q_d=Phi_(2d)(beta^b), S_d its complete ordinary descendant forest, H_d=sum v_beta(p+1), c_d=v_gamma(Q_d)+sum v_gamma(p+1), F_d=prod(1+1/p). Exact unique supply gives disjoint forests and Q_d F_d=beta^H_d gamma^c_d, 1<=F_d<2. Include d=1 in both sources (on five side its direct 2 factor is counted in c_d). Let r=omega(u), L,s>=1 fixed, ell_L=1+ceil(log2(L+2)), K=2^50 ell_L.

THEOREM. For either source, the number of packets with 1<=c_d<=L and omega(d)<=s is at most

    10(2K)^(2^s+2) + E_beta,
    E_5=0, E_2=1+20r.

The exceptional binary term is needed only when b=2; it bounds packets with m=2, mu(rad d)=+1 and T_d=5/4. For s=1 even this exception is just the base packet. Equivalently nonexceptional count O_s((log(L+2))^(2^s+2)), independent of host rank and all other charges. More precisely each nonexceptional packet either has bd <= (2K)^(2^s), or contains a leaf lambda with log2(lambda+1) <= 3(2K)^(2^(s-1)+1). This is not an upper bound on all its labels or on bd in the latter case.

## Normalization and uniform gap from a rational core

R=rad(d), m=b*d/R, x=beta^-m, f_d=Q_d/beta^(b phi(d))=prod_{z|R}(1+x^z)^mu(R/z). All z odd, sum x^z <= x/(1-x^2)<=2/3, so 1/3<=f_d<=3. For positive cross charge c<=L, T=f_d F_d=beta^j gamma^c, j=H_d-b phi(d), 1/3<=T<=6, |j|<=3L+3, T!=1.

Use the positive-real rational form of Matveev's theorem: log|alpha_1^b1 ... alpha_t^bt-1| > -1.4*30^(t+3)*t^4.5*(1+log B)*prod A_i, where B>=max|b_i|, A_i>=max(h(alpha_i),|log alpha_i|,0.16), for nonzero expression, degree 1. Delete zero exponents. References Matveev 2000 DOI10.1070/IM2000v064n06ABEH000314; Theorem 4 in Garcia Lomeli and Hernandez, INTEGERS 18 A84 (2018), printed p3, screenshot checked; also Theorem 2.1 DOI10.1016/j.jnt.2020.05.005. No unproved analytic conjecture.

In particular |T-1|>2^-K. For a prefix R0 consisting of the first j0 distinct radical primes, put P0=prod R0 (empty product1), g=Phi_(2P0)(beta^m)/beta^(m phi(P0)) and epsilon=(-1)^(omega(R)-j0). The log height of g is <=m phi(P0) log beta+log3<=3mP0, and 1/3<=g,g^epsilon<=3. If T/g^epsilon!=1, apply Matveev with at most three rational bases beta,gamma,g, exponents j,c,-epsilon, heights bounded by 2,2,3mP0 and B=4L+8. Since 1+ln B<=4ell_L, even the crude constant bound 2*2^30*2^8*2^4*4/ln2<2^50 gives

    |T/g^epsilon-1| > 2^(-K mP0).

The two-base bound follows by the same looser constant. This application does not require multiplicative independence of all three bases; only the displayed expression must be nonzero.

## Classification of exact smooth core equality

The numerator Q0=Phi_(2P0)(beta^m) is >1 (P0=1 trivial, otherwise phi(P0)>=2 and f>=1/3). It is coprime to beta. For beta=5 and P0>1, v2(Q0)=0 because v2(5^(mz)+1)=1 for every odd z; the Mobius coefficients sum to zero. For P0=1, 5^m+1 has v2=1 and odd part>1. Thus Q0 has an ordinary prime in either case.

For beta=2, P0>1, Q0 odd. By LTE v5(2^(mz)+1)=0 when m is not 2 mod4; otherwise it equals v5(2^m+1)+v5(z). Summation over squarefree P0 shows v5(Q0)=1 only when P0=5 and m=2 mod4, and 0 otherwise. In the sole nonzero case Q0=(t^5+1)/(t+1)>5 for t=2^m>=4. For P0=1, 2^m+1=5^k is possible only m=2,k=1: for m>=3 reduction mod8 forces k even, then the two powers of 2 (5^(k/2)-1),(5^(k/2)+1), both >=4, cannot differ by 2. Small m direct. Hence g^epsilon can be the smooth signature T only for beta=2,m=2,P0=1,epsilon=+1,T=5/4 (epsilon=-1 gives 4/5 with negative cross exponent). Since m=b*d/rad(d), this implies b=2, d squarefree, even radical rank, c_d=1. Remove these exceptions throughout the next argument.

## Prefix stopping and finite leaf windows

For large m>K+5, |f_d-1|<=2x<2^(-K-4), by signed product estimate for x<=1/4. Since T>=f_d and |T-1|>2^-K, T>1. Then F_d-1>2^(-K-3).

For m<=K+5<=2K, start with empty prefix P0=1. If the next radical prime is q, factors indexed by divisors of P0 give exactly g^epsilon; every other factor has odd index >=q. The sum of their x^z is at most x^q/(1-x^2)<=4 x^q/3; hence |f_d/g^epsilon-1|<=3*2^(-m q) (q>=3, sum<=1/6). If q>2K P0, this is <(1/2)2^(-K mP0). Since T>=f_d, the nonzero Matveev gap yields

    F_d-1 = (T-f_d)/f_d > 2^(-K mP0)/18 > 2^(-K mP0-5).

Otherwise append q. The new prefix product satisfies P_next<=2K P0^2. After j0 appended primes, P0<=(2K)^(2^j0-1). If the process never stops before all at most s primes are appended, bd=m rad(d)<=(2K)^(2^s). There are at most that many such d in any actual source. If stopped at j0<=s-1, the gap exponent H=K mP0+5 <= (2K)^(2^(s-1)+1)+5.

Path partition: choose one child at each internal vertex, producing disjoint upward paths from leaves lambda, each path factor <=(lambda+1)/(lambda-1) by telescoping using successive label >=2p-1. This is the Graham-type bound, see Graham 1989, Fibonacci Quarterly 27 pp317-322, p320 image checked. A leaf has lambda+1=beta^h gamma^w, h>=0,0<=w<=L. If all leaves>B, sum of path excesses <=4 sum_{w=0..L,h>=0,beta^h gamma^w>B+1} beta^-h gamma^-w <8(L+1)/(B+1). The product bound F-1<=S/(1-S) shows F-1>=2^-H forces a leaf <=2^(H+5)(L+1). Combining stopped and large-m branches yields log2(lambda+1)<3(2K)^(2^(s-1)+1)-1. Both exponents are nonnegative integers each bounded by log2(lambda+1). Hence at most [3(2K)^(2^(s-1)+1)]^2 possible labels, shared by ALL such packets, regardless of actual radical primes. Disjointness counts them. Together with the small-index branch this gives <=10(2K)^(2^s+2) nonexceptional packets.

## Exceptional count

For beta=2,b=m=2,d squarefree even radical and T=5/4, count d=1 once. For d>1 let q=min prime divisor d, y=4^-q. Leading f factors give f=(5/4)/(1+y) times a signed tail with sum <=y/15. Thus y/2<=F_d-1<=2y. Every vertex >=1/(2y); if all leaves>128/y, use w<=1 in the preceding path tail bound to obtain F_d-1<y/2, contradiction. A leaf lies in [1/(2y),128/y], so lambda+1 in [1/(2y),129/y], ratio<=258<512. For each w=0,1 at most 10 possible heights h, hence <=20 labels at each q. There are at most r possible q; disjointness gives <=1+20r. This is the previously identified exception handled without discarding the original branch.

## Rank-two local concentration

For squarefree d=q_i q_j, r=omega(u), there are binom(r,2) packets. On the five side each is positive because Q_d is odd >1, coprime to 5, and its nonempty forest has positive dyadic charge. On the binary side at most six such packets can be pure: positive Mobius sign gives 1<f<=9/5 by (1+x)(1-S)>1 and upper (1+x)/(1-S) with S<=x^3/(1-x^2). For c_d=0, fF is a power of 2 in (1,18/5), hence 2, F>=10/9. Seven disjoint such forests would exceed total abundance 2 since (10/9)^7>2. Under original high-dyadic H2 stronger pure exclusions are already known. With s=2, the new bound is O(log(L+2)^6)+1+20r. Choose a sufficiently small absolute kappa>0 and L=floor(exp(kappa*r^(1/3))). For all sufficiently large r, fewer than half of binom(r,2) have zero or charge <=L. Thus at least half of ALL rank-two squarefree packets have c_d>floor(exp(kappa*r^(1/3))), irrespective of the other packet charges. This is local distribution, not a stronger global tau estimate than auxiliary-prime-local-charge. At fixed e, X<=e and earlier global bound fixes the rank, but the stopped branch allows unbounded bd with a bounded leaf and moving ancestors. The remaining obstruction is not removed. Full H2, fixed-e finiteness, unbounded-transfer exclusion remain open.

## Verification and provenance

Actually ran standard-library Python checker in working container, exit 0, output retained: binary_core_LTE_controls=90, core_normalizations_and_smoothness=192, five_core_LTE_controls=90, known_E_balances=3, known_E_packet_controls=6, leaf_tail_controls=84, prefix_recursion_controls=84, prefix_tail_controls=384, smooth_exception_controls=7, TOTAL_CONTROL_GROUPS=940, PASS. Direct recursive integer cyclotomic factors compared against Mobius normalization. Known E cases (2,1),(6,1),(18,4) outside literal H2; other tests synthetic algebraic controls. These do not verify the external Matveev theorem, replace proof, or certify H2. No new Lean kernel, axiom audit, official checker or official submission. No old-fork write or assignment changes. Prior reported 6465 count was not independently replayed in this turn; only current executed 940 claimed. Current public #1052 still open (erdosproblems.com/1052, outside working report checked). Single compact new report and checker; no duplicated archives.
