# Root-to-leaf distortion bounds for cyclotomic packets; first-power far-scale capacity tightness

2026-12-11 JST. Status M/C/O: mathematical proofs and exact finite arithmetic regressions, not a solution of an official open node. Initial research-main read gave an internal connector error; a later fresh read succeeded at `ab682916c965231b6d725cf7d5a6f150f302f3df`. Latest ledger at that read: `e30eeac98b92ea37921ec66565d8e61ed5ac765b`. Workflow `c8eec8f1bd98c0589df86fc8a17728f7ad53be0e`, verification `fee1ace03945d460fdcefe86e70a28de4395f539`. Read the previous hybrid-capacity-packet-arms-20261211/PROOF.md (blob a97a2de433c18505cfcbb8cde60d34da55fa4c8d), the recovered capacity-moments report, scaled-two-leaf-packets-20261209, and the concurrent sparse-trinomial-mass-20261211 report. Targeted ledger comparisons, not an exhaustive historical or priority audit. Fresh official R2 source read returned HTTP429 (haproxy queue timeout), so no further GitHub calls or remote writes this round, following research policy. Prior exact parent/R2 blobs bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 retained as provenance, NOT claimed newly read. Assigned ID Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, its .R2.H1 and .R2.H2, sibling R3.H1, root Erdos1052.erdos_1052. All single-five results below hold on the broader exact balance domain, thus no literal official hypotheses changed, both e parities included. No official closure, submission, new Lean proof, or complete tree/lease audit.

## A. Exact multiplicative root-to-leaf distortion bound, both sources

Use the exact single-five balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_(p in P)p,

where a,e>=1 and P consists of distinct odd primes excluding 5. Write (beta,gamma)=(2,5) or (5,2), source exponent b*u (b dyadic, u odd), d|u, R=rad(d), N=b*d, m=N/R, Q_d=Phi_(2d)(beta^b)=Phi_(2R)(beta^m). The ordinary prime factors of Q_d have valuation one in the full balance. Their complete descendant trees are therefore disjoint, closed under ordinary children, and intrinsic. Set F=prod_(p in packet)(1+1/p), H=sum of beta-valuations of the rows, nu=v_gamma(Q_d), c=nu+sum of gamma-valuations of the rows. The true ordinary root product is Q_d/gamma^nu. Cancellation gives Q_d F=beta^H gamma^c, with 1<=F<2. This includes empty packets, either source, both parities, c=0, and b=2. No prior analytic certificate is needed for Section A.

Normalize f=Q_d/beta^(b phi(d)), T=f F=beta^j gamma^c with j=H-b phi(d). By the Mobius product,

    f=prod_(z|R)(1+beta^(-m z))^mu(R/z).

The sum of beta^(-m z) over all positive odd z is <=2/3, so 1/3<=f<=3 by geometric product bounds and 1/3<=T<6. Strip ONLY the final factor (1+beta^(-N)), whose exponent is mu(1)=1. Write

    f0=f/(1+beta^(-N)), V=T/f0=F(1+beta^(-N))=A/D,

A,D positive integers in lowest terms. Then V-F=F beta^(-N)<2 beta^(-N). Since the denominator of T is <=3 gamma^c (if j<0 use T>=1/3),

    D <= 3 gamma^c prod_(z|R,z<R)(beta^(m z)+1),
    log2 D <= c log2 gamma + 2 + (1+log2 beta)N(sigma(R)/R-1).      (1)

The last step bounds the logarithm of each factor by 1+m z log2 beta and uses m>=1. sigma(R) is the ordinary divisor sum, not the unitary divisor sum.

For the complete ordinary root trees T_i, let r_i be their true root prime and l_i their smallest leaf. Sort by nondecreasing l_i, and set

    D_i = log(r_i)/log(l_i) >=1,
    Bcal = prod_(i=1..t)(1+2 D_i), U=128 D,
    P_i=prod_(j<=i)r_j, B_i=prod_(j<=i)(1+2D_j).

Empty products equal one. D_i are real logarithmic ratios (or may be replaced by any larger real numbers). The new theorem is

    Q_d <= gamma^c (128 D)^Bcal.                                 (2)

Consequently,

    N log2 beta prod_(q|R prime)(1-1/q)
      <= c log2 gamma + 2
        + Bcal [c log2 gamma + 9
                  + (1+log2 beta)N(sigma(R)/R-1)].                (3)

Proof: Let F_i be the abundance of the first i complete trees. Their internal ordinary prime factors cancel, so the reduced denominator of F_i divides P_i. Since F_i<=F<V, exact integer separation gives

    V-F_i >= 1/(D P_i).                                           (4)

In the union of the remaining trees, all leaves s are >=l_(i+1). They have s+1=2^h5^w, h>=1,w>=0; distinct leaves give distinct values. Choose one child at each nonleaf to partition the forest into disjoint ascending leaf-starting paths. Each step satisfies y-1>=2(x-1), hence the reciprocal sum on a path starting s is <=2/(s-1). The absolute geometric sum of (2^h5^w)^(-1/2) is (sqrt(2)-1)^(-1)(1-1/sqrt(5))^(-1)<6. Thus the reciprocal sum in the remaining trees is at most 24/sqrt(l_(i+1)), using 1/(s-1)<=2/(s+1). The loss of abundance F-F_i is at most F times that sum (1-prod(1+x)^(-1)<=sum x for x>=0), so

    V-F_i <= 48/sqrt(l_(i+1)) + 2 beta^(-N).                       (5)

If 4 D P_i<=beta^N, (4)-(5) imply l_(i+1)<(128 D P_i)^2. By the definition of D_(i+1),

    U P_(i+1) <= (U P_i)^(1+2D_(i+1)).                            (6)

Starting at P_0=B_0=1, this yields U P_i<=U^B_i for every completed step. If a first step fails 4 D P_i<=beta^N, then beta^N<4 D P_i, and Q_d<=3 beta^(b phi(d))<=3 beta^N<12 D P_i<U P_i<=U^B_i<=U^Bcal. Thus (2) already holds, even if the remaining trees are extremely large. If every step is completed, Q_d=gamma^nu P_t<=gamma^c U^Bcal. Empty packets also satisfy (2). This proves (2); the lower bound Q_d>=beta^(b phi(d))/3 and (1) prove (3).

### A1. Consequences without a radical-rank or charge-count assumption

On ANY sequence of actual packets with N->infinity, c/N->0 and sum_(q|R)1/q->0, (3) forces Bcal->infinity. Indeed phi(d)/d=prod(1-1/q)->1 and sigma(R)/R=prod(1+1/q)->1. There is no bound on the number of radical primes, total leaves or internal exceptions, charges of other packets, global X/e, or tree depth. Equivalently, a uniformly bounded product of the root distortion factors rules out simultaneous local relative-charge vanishing and radical reciprocal-sum vanishing. It controls the case of unbounded c provided c=o(N). If the number of roots is uniformly bounded, at least one D_i must tend to infinity along a further subsequence. If all D_i<=Dmax, (3) instead supplies an explicit logarithmic lower bound on the number t of roots via Bcal<=(1+2Dmax)^t. This is a conditional finite-class obstruction, not a universal cap on roots or growth ratios.

For a genuine pure multiplier-two arm starting at a pure Mersenne leaf l=2^h-1, h is prime. A length of h doubling steps produces a label divisible by l and strictly larger than l, since 2^h=1 mod l; hence at most h-1 steps. Its root is 2^j(l-1)+1 <=(l^2+1)/2<l^2. Thus D_i<2 for such a tree even if h and its length grow. If a packet has bounded true-root count, all but a bounded number of its root trees are pure unit arms, and the remaining trees' D_i are bounded, Bcal is bounded. No primality assumption about formal nonunit arms is made here. The concurrent sparse-trinomial-mass report treats all-depth mass of unit arms by a different, source-cofactor/sieve method; it is credited but not needed for (2)-(3).

## B. Effective finite-index theorem for all positive packets with bounded local charge, rank and distortion

THEOREM. Fix C>=1, s0>=0, Bstar>=1. Among actual packets as above satisfying

    1<=c<=C, omega(d)<=s0, Bcal<=Bstar,

N=b*d has an effective finite upper bound depending only on C,s0,Bstar. This covers b=2 as well as b=1 or >=4, both beta=2 and beta=5. No global leaf, internal-exception, transfer or opposite-source exponent bound. It is NOT an absolute bound for all H2 packets. Earlier hybrid-capacity-packet-arms Section B treated b=1 or >=4 using a different local two-arm alternative; earlier scaled-two-leaf-packets treated the b=2 smooth exception by two same-scale leaves. This theorem supplies a distinct sufficient condition that also eliminates that exception. It uses elementary finite rational gaps and (3), not the prior CRT/single-ray irrationality certificates.

### B1. Effective finite-root gap, even if internal forests are unbounded

The bound Bcal<=Bstar implies t<=J0=floor(log_3 Bstar) and D_i<=Dmax=max(1,ceil(Bstar)), since every factor>=3. Work in the larger class of intrinsic forests with at most J0 true roots and r_i<=l_i^Dmax, F<2, excluding any specified finite set of forbidden ordinary primes. In a sequence of such forests, pass to a subsequence fixing root count, and for each ordered root position its label either stabilizes or tends to infinity. Stabilized root trees are intrinsic and hence fixed. Diverging roots have minimum leaves ->infinity, so the union of these trees has abundance tending to 1 by the smooth-leaf bound used in (5). Thus every limit of abundance is a product of finitely many allowed ordinary factors (indeed the abundance of a finite union of allowed intrinsic trees). If the fixed union itself has abundance 2 while finite forests have F<2, it is impossible by eventual inclusion; for the rational targets used below no finite allowed abundance equals the target at all.

For a fixed rational V not equal to ANY finite allowed abundance, an effective positive two-sided gap exists: enumerate finite intrinsic forests in the enlarged class rooted at primes<=M=2^(2Dmax j). Include empty forest, check disjointness, F<2, root/leaf inequalities and forbidden set by exact finite factorization. Let delta_j be the minimum |V-F| in this finite list, positive. Some j satisfies delta_j>96*2^(-j); otherwise a sequence of listed forests would converge to V, contradicting the previous paragraph. Omitting roots>M from any full forest loses at most 48*2^(-j) in abundance. At the terminating j the full forest differs from V by at least delta_j-48*2^(-j)>0. This is an effective terminating search; no actual numerical execution of this potentially enormous search is claimed.

### B2. Recursion on radical prefix and smooth-core exception

There are finitely many signatures T=beta^j gamma^c in [1/3,6], 1<=c<=C. Such T !=1, and cannot equal F of any nonempty finite ordinary prime set: its largest ordinary prime remains in the reduced denominator of that product, whereas T has only 2,5 factors. Thus T is not any finite ordinary abundance. The geometric estimate |f-1|<=4 beta^(-m) yields |F-T|<=72 beta^(-m). Apply B1 to each T: m must be effectively bounded. Then b|m and omega(d)<=s0 give finitely many b,m,r=omega(d),T cases.

For fixed m,r, build a sorted prefix R0 of the r radical primes, starting at 1. If i=omega(R0)<r, let q be the next prime, eps=(-1)^(r-i), Q0=Phi_(2R0)(beta^m), g=Q0/beta^(m phi(R0)). The Mobius product splits into g^eps and factors indexed by z>=q. Uniform geometric tail gives |f/g^eps-1|<=4 beta^(-m q), so |F-T/g^eps|<=1000 beta^(-m q). Since R0 is a proper divisor of R, Q0 and Q_d=Phi_(2R)(beta^m) are distinct cyclotomic factors of beta^N+1; their product divides the actual source beta^(b*u)+1. Unique valuation-one ordinary supply forbids every ordinary prime of Q0 from the packet forest for Q_d (both roots and descendants).

If Q0 has an ordinary prime factor, V=T/g^eps cannot be the abundance of any allowed finite ordinary subset. For eps=+1 the denominator of V contains a forbidden ordinary prime. For eps=-1 its denominator is smooth, excluding every nonempty finite subset by the largest-prime argument, and V!=1 because Q0 has an ordinary factor. Apply B1 with these forbidden primes, obtaining an effective upper bound on q. Append bounded q and recurse at most s0 times.

For completeness, classify exactly when Q0 lacks an ordinary prime. It is >1 (all complex cyclotomic root distances from beta^m>=2 exceed 1), coprime beta. For beta=5, v2(Q0)=1 if R0=1 and 0 otherwise by the Mobius sum, so Q0 has an ordinary prime. For beta=2 and R0>1, v5(Q0)=0 unless m=2 mod4 and R0=5, in which case v5(Q0)=1. This follows by LTE v5(2^(m z)+1)=v5(2^m+1)+v5(z) for odd z when m=2 mod4, and Mobius summation; otherwise all those valuations vanish. In the possible nonzero case Q0=(2^(5m)+1)/(2^m+1)>5. For R0=1, smoothness would require 2^m+1=5^w; m>=3 implies w even by mod8, and (5^(w/2)-1)(5^(w/2)+1)=2^m gives two even powers of two differing by 2, impossible. The only case is beta=2,m=2,R0=1,Q0=5,g=5/4. Thus smooth V=T/g^eps is still excluded unless V=1. That equality forces eps=+1,T=5/4,c=1,b=2,d=R squarefree of positive even rank. This is the genuine smooth exception, with q the smallest radical prime. Here apply (3) directly: choose an integer q0 so that (1-1/q0)^s0>=3/4 and (1+1/q0)^s0-1<=1/(12 Bstar), possible effectively. If q>=q0, (3) implies

    (3/4)N <= 5 + 12 Bstar + N/6,
    N <= 2(5+12 Bstar),

using log2(5)<3. In particular q<=N is bounded even in the exception. Otherwise q<q0. Append q as above. At full prefix N=mR is bounded on the resulting finite recursion tree. This proves the effective finite-index theorem with no unresolved b=2 smooth limit. No assumption that bounded Bcal follows from bounded L or W is made.

### B3. Connection to actual H2

For a=b*u, the full-order binary packet d=u has N=a. If it is positive and c,omega(u),Bcal are uniformly bounded, theorem B bounds a. In the literal high-dyadic width-eight branch, earlier reserved-root-width-eight and charge-width-packet-merger give all positive binary packets and tau(u)<=7 (so bounded radical rank); at bounded X, c<=X. Then controlling Bcal only in the full-order packet would suffice, not controlling all global leaves/exceptions. Bounded Bcal is not proved there. In the b=2 smooth exception at bounded charge/rank, there is no escaping family with bounded true-root count and bounded root-to-minimum-leaf ratios, even though the previous two-arm theorem required special treatment. This is a new finite-class theorem, not a closure of the full b=2 branch.

## C. First-power, far-scale hybrid capacity theorem for arbitrary unitary perfect numbers

Use the previous hybrid report's weighted sieve lemma (its elementary Selberg argument explicitly read): for each fixed K>=0 and any even D>=2, with W(D)=prod_(odd primes q|D) q/(q-1), there is a computable A_K and a tail function E_K(Y)->0 such that

    sum_(m odd, omega(m)<=K, Dm-1 prime) 1/m <= A_K W(D),
    sum_(same m>=Y) 1/m <= E_K(Y) W(D).                            (7)

No new analytic assumption; the inherited proof is in hybrid-capacity-packet-arms-20261211/PROOF.md A1, not fully independently reexecuted this round. Section C needs (7) only. Let S be all odd split bases (each receives supply from two or more distinct component numerators), U all other odd prime-power components. U forest and prime leaves as in preceding reports. For integer d0>=1 define the strictly more selective incidence capacity

    N_q[d0] = #{prime leaves s: v_q(s+1)=1 and s+1>=q^d0}.

This counts only occurrences with valuation exactly one, and sufficiently large leaf scale relative to q; never counts q-power occurrences of valuation >=2. It is <=N_q<=e_q. For fixed k>=1, d0>=1 define

    C_(k,d0)^1(n) = sum_(q in S) min(1/(q-1), N_q[d0]/q^k).

THEOREM C. If this quantity is uniformly bounded in any class of actual UPNs, their full odd-component reciprocal tails tend uniformly to zero. In particular it is sufficient that the harmonic sum of the exceptional primes failing N_q[d0]<=A q^eta be uniformly bounded, for any fixed A,eta>=0 (use k=ceil(eta)+2). Neither capacities at valuation>=2 nor close-scale first-power incidences need be controlled. This is a weaker sufficient hypothesis than the previous hybrid criterion; no claim of an actual infinite UPN family separating the criteria.

### C1. Capacity estimate with far-scale selection

For any G subset S, B>=2, r>=1, suppose a prime leaf s contains at least r+d0-1 distinct G factors q>B at valuation exactly1. Choose the r smallest among these factors. Each chosen q has at least d0 distinct factors >=q including itself, so s+1>=q^d0. Also s-1>=product of the r chosen primes. AM-GM and summation of incidences give

    sum of 1/(s-1) over these leaves <=(1/r)sum_(q in G,q>B) N_q[d0]/q^r.  (8)

If the G moment at k is <=M, r=k+1 gives <=M/(r B). Thus for fixed B large the mass of leaves with more than floor(B)+r+d0-2 first-power G factors is uniformly small. Crucially, no assumption is made on their remaining higher-exponent factors.

### C2. Absorb the entire squarefull part at finite cost

Split each prime leaf successor uniquely as s+1=2^h u v, with u odd squarefree containing the odd factors of exponent exactly1, and v odd squarefull (all positive exponents >=2), gcd(u,v)=1. Choose S=G disjoint union H with sum_G N_q[d0]/q^k<=M, sum_H1/(q-1)<=T, both fixed (minimum-cost partition gives this). The higher-exponent part has absolute weighted mass

    sum_(v odd squarefull) W(v)/v
       = prod_(q odd prime)(1+1/(q-1)^2) <= exp(1)<3.             (9)

The equality uses nonnegative Euler series; the exponent bound follows from sum_(m>=2)m^-2<=1. Similarly sum W(v)/v^(3/4)<exp(6), because W(q)q^(-3/2)/(1-q^(-3/4))<3 q^(-3/2) and sum_(m>=3)m^-3/2<2. In particular the tail of (9) above Y is <=exp(6)Y^(-1/4). No bound on the squarefull alphabet or exponents, nor on |S|. This is why the earlier counts of all incidences are not needed.

Discard the high-complexity G leaves from (8). The others have u=u_G u_H, with omega(u_G)<=K=floor(B)+r+d0-2, u_G supported in G, u_H in H. Apply (7) with D=2^h v u_H and m=u_G. The inequality 1/(s-1)<=2/(s+1) holds for prime s>=3. Use W(D)<=W(v)exp(T); sum over h costs 1, over v costs <3 by (9), and over squarefree u_H with j factors costs at most T^j/j! via elementary symmetric sums of 1/q. Hence the total reciprocal mass of the leaves with omega(u_H)>J is at most

    6 A_K exp(T) sum_(j>J) T^j/j! .                              (10)

This tends uniformly to zero. The remaining leaves have omega(u)<=K+J. Their reciprocal tails vanish uniformly, independent of S: apply (7) with D=2^h v and m=u, sum over large h by geometric series, large v by (9)'s weighted tail, and for finitely many small h,v use E_(K+J)(Y) as s grows. First fix B, then J, then the leaf cutoff. Higher prime-power (nonprime) leaves always have uniform inverse tails by the universal square-power bound. Finally partition U into leaf-starting ascending paths; for H>=3 and b^2>=H,

    sum_(all odd components x>b^2)1/x
       <= 2H/(b^2-1) + 2 sum_(unsplit leaves s>H)1/(s-1) + 2/b.

The last term covers split components, all with exponent>=2. This proves C. All choices of cutoffs are effective from (7) and the geometric estimates. This extends the previous hybrid criterion to a stricter subset of actual leaf incidences and does not assert that its new cost is universally bounded.

### C3. Positive escaped mass demands many actual far-scale first-power superpolynomial capacities

For a sequence of distinct UPNs extract a->infinity (fixed-component finiteness and v2 budget) and stabilize odd component membership by diagonal subsequence. Let recurring set C_*, F(C_*)=prod(1+1/x)<=2, delta=ln(2/F(C_*))>=0. If delta>0, the preceding uniform tail theorem and its contrapositive give, for EVERY fixed d0,k>=1,B>=2,

    sum_(q in S,q>B) min(1/(q-1), N_q[d0]/q^k) -> infinity.

A bounded subsequence contradicts delta>0 because the finitely many q<=B cost a bounded harmonic sum. In particular for EVERY fixed A>0, eta>=0, d0>=1 and B>=2,

    sum_(q in S,q>B,N_q[d0]>A q^eta) 1/(q-1) -> infinity.          (11)

Even if capacities N_q and e_q are huge, their high-exponent incidences alone cannot cause mass escape. There is a stronger local mass assertion. For every fixed integer M0>=1, the liminf of the reciprocal mass of prime leaves having at least M0 distinct split primes q>B satisfying v_q(s+1)=1, s+1>=q^d0 and N_q[d0]>A q^eta is at least delta/2. Proof: use the path bound from C2 and uniform reciprocal tails of leaves with bounded omega(u) (proved by (7),(9)) and of nonprime leaves. At each fixed component cutoff the tail log mass tends to >=delta. Sending the component cutoff to infinity, then leaf cutoff H to infinity, gives liminf mass >=delta/2 for prime leaves above any fixed H with arbitrarily prescribed fixed threshold on omega(u). Fix H>=B, r=ceil(eta)+2. Call q heavy if N_q[d0]>A q^eta. A leaf with sufficiently many distinct first-power factors >H either has >=M0+d0-1 heavy factors or >=r+d0-1 light factors. The first type contains >=M0 heavy factors with s+1>=q^d0, since at most d0-1 distinct factors can violate q^d0<=s+1 (their product would otherwise exceed s+1). The second type has mass <=(A/r)sum_(integer q>H)q^(eta-r)<=A/(r floor(H)) by (8). Choose the fixed threshold on omega(u) above floor(H)+(M0+d0-2)+(r+d0-2), then let H->infinity. This proves the local mass assertion. These are unconditional NECESSARY conditions in the positive-delta branch, not a proof that delta>0 or delta=0 is impossible.

## D. Status and limitations

This round gives a new elementary quantitative packet inequality, a finite-index theorem under bounded positive local charge/rank/root-distortion product including the exceptional b=2 case, and a stronger hybrid criterion for general UPNs. The general mass-preserving infinite recurring limit, universal Bcal bound, universal first-power capacity bound, and two-or-more independently escaping ordinary branches remain open. The packet theorem does not bound local c or radical rank; the root criterion does not automatically follow from bounded L. Both e parities and sibling scope maintained. Prior Selberg inequality (7) is explicitly credited and not wholly independently rerun. Section A and B are elementary, no reliance on prior CRT/pure-gap certificates. Exact check.py regressions verify cancellation/denominator estimates, root growth recursion, real-to-integer bound directions by rational cross-products, squarefull Euler sums and far-scale incidence assignments, with known UPNs and local relaxed forest examples. Finite tests not proofs by sampling and not H2 witnesses. Lean and Lake absent; no kernel/axiom/official checker or submission. Public problem open at https://www.erdosproblems.com/1052 and https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean. Classical fixed-count finiteness Subbarao-Warren 1966, Thm 4, DOI10.4153/CMB-1966-018-4. No global novelty claim or completion percentage.
