# Same-scale joint supply, explicit escape rates, and small-base exchange

2026-12-11 JST. M/C/O: paper-level mathematical deductions and exact finite certificates; no open official node solved. Initial research main `f92863a659be41cb3e6ebde8d88341ca2c8e99f3`, ledger `91b7bdc153a8168cefc89a4c846b5919f0b5a06d`. Current workflow `c8eec8f1bd98c0589df86fc8a17728f7ad53be0e`, verification `fee1ace03945d460fdcefe86e70a28de4395f539`, storage guard `f804502402a6d60538e655d44072a3077f239f81` read. Prior `cut-incidence-feedback-core-20261211` (670b8b40429cc1dd8e700818d488309ed183197e), `laminar-mincut-tightness-20261211` (78138cddc2032f9f70e6244e85ca8c85cdd93c30), `net-supply-mincut-limit-20261211` (feac564d7e1b43e7a14d209278d1cdde46345fea), `hybrid-capacity-packet-arms-20261211` (a97a2de433c18505cfcbb8cde60d34da55fa4c8d). Read concurrent `ancestor-charge-gap-20261211`, `source-character-rank-20261211`, `hierarchical-compression-20261211`; targeted ledger comparison. These reports do not settle all diffuse or full-mass escape. Prior five-source support/collision certificates credited (`parity-charge-four-suppliers-20261210`, blob 51abd6f5aa1fad8af820f50bdd8fb4002bafb3ce).

Official parent `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8` and R2 `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6` fetched from main again; PR #169273 merged 2026-12-05 00:05:04Z rechecked. Target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`, its `.R2.H1` (leaf bound), `.R2.H2` (exception bound at fixed L), sibling `.R3.H1` and root #1052. Both e parities, all literal conditions retained. Root problem search index and Formal Conjectures definition still research open; direct Erdős website access blocked in this session. No exhaustive official tree/lease/competing-work or historical novelty audit.

## 1. Elementary local matching inequality (all UPNs)

Write components x_p=p^e_p, prod(x_p+1)=2 prod x_p, binary component 2^a. S=odd split bases, supplied by >=2 distinct component numerators. Nonhub (unsplit) odd components receive entire supply from one parent. Their forest has increasing reverse edges y-1>=2(x-1). A prime leaf s in this forest is a prime label with no unsplit child; all its odd successor factors are split bases. Write s+1=2^h v u with h>=1, v odd squarefull, u odd squarefree consisting precisely of odd factors of valuation 1; gcd(u,v)=1. Denote omega_1(s+1)=omega(u).

For X=2^t>=4 and nonempty I subset S, let Q_I=prod_(q in I)q and N_I(X)=#prime leaves s in [X,2X) with every q in I occurring to valuation exactly1 in s+1. This is LOCAL to the dyadic band, not the earlier host-wide incidence count. Exact valuation balance N_I(X)<=min_(q in I)e_q, and prior cut-incidence theorem gives N_I(X)<2 min_(q in I)b(q), where b is base-two log minimum incoming cut capacity. Also

    N_I(X)<=1+X/Q_I.                                          (1)

Indeed all s+1 are distinct multiples of Q_I in an interval of length X. This deliberately ignores extra even and prime restrictions.

Fix integers j>=1,r>=2 and real L>=0, call j-tuple light if N_I(X)<=L. Every leaf containing r pairwise disjoint light tuples I_1,...,I_r satisfies prod Q_Ii <=(s+1)/2<=X, so at least one of those light tuples has Q_I<=X^(1/r). Distinct sets of primes have distinct products, hence at most floor(X^(1/r)) such tuples. Their incidence union has at most L floor(X^(1/r)) leaves. Thus the total reciprocal mass of all leaves admitting such a matching is

    <= L floor(X^(1/r))/(X-1).                               (2)

No restriction on r,j as X changes, number of targets, or graph structure. This is simpler than the alternative AM-GM bound: for a cutoff B, light tuples with Q_I<=B cost LB/(X-1); disjoint matching with all Q_I>B costs at most L/(r(r-1)B^(r-1)). Both follow by counting incidences; (2) eliminates the second term via product pigeonhole. In particular L=X^alpha, 0<alpha<1, r>1/(1-alpha) gives a geometrically summable mass O(X^(alpha+1/r-1)) over bands. For any remaining leaf, delete at most j(r-1) factors belonging to a maximal light matching: every j-subset of the remaining first-power factors has local capacity >L. Thus bounded first-power complexity tails plus (2) already imply, under positive escaped mass delta, arbitrarily large fixed-order heavy cliques in individual bands, not merely host-wide. The next section removes the arbitrary slow diagonal choice and gives a concrete rate.

## 2. Growing first-power complexity sieve and explicit same-scale escape rates

Use the established absolute weighted prime-pair sieve from `hybrid-capacity-packet-arms-20261211/PROOF.md` A1 (read its elementary Selberg derivation): for even D>=2, y>=3,

    #{q<=y: q and Dq-1 prime} <= C_0 W(D)y/(ln y)^2,
    W(D)=prod_(odd p|D)p/(p-1), C_0=2^24.

Its proof is inherited, not independently fully rerun; any absolute constant C_0 suffices for our asymptotic conclusion. Prior elementary Euler product gives sum_(v odd squarefull) W(v)/v <3, and squarefull count <=3 sqrt T (v=b^2 c^3, c squarefree) gives sum_(v>Y)1/v<=6/sqrt Y. Also H(X)=sum_(odd prime q<=2X)1/(q-1)<=64(1+ln ln(2X)), by the elementary Euler-product bound at 1+1/ln(2X).

### 2.1 A growing-complexity upper bound (all primes, not just UPNs)

For ANY integer K>=1 count prime s in [X,2X) with omega_1(s+1)<=K. Write s+1=D u with D=2^h v, v odd squarefull. If D>sqrt X, then either 2^h>X^(1/4) (at most 2 X^(3/4) integers) or v>X^(1/4) (at most 2X sum_(v>X^(1/4))1/v<=12 X^(7/8) integers). The total exceptional count <=14 X^(7/8). Otherwise u>=sqrt X; choose an exponent-one prime q>=X^(1/(2K)), write u=zq, with z odd squarefree, omega(z)<=K-1. For fixed D,z, y=2X/(Dz)>=q>=3, ln y>=ln X/(2K). The prime-pair sieve gives count <=8 C_0 K^2 X W(Dz)/(Dz (ln X)^2). W(Dz)<=W(D)W(z). Summing over D costs <3 (sum_(h>=1)2^-h=1); summing over z costs at most sum_(i=0..K-1)H(X)^i/i! <=K[64(1+ln ln(2X))]^(K-1). Thus, for each X=2^t>=4,

    sum_{prime s in [X,2X), omega_1(s+1)<=K}1/(s-1)
    <= 2^31 K^3 [64(1+ln ln(2X))]^(K-1)/(ln X)^2 +32 X^(-1/8).  (3)

Constants loose; no dependence on any UPN. The crucial point is the explicit dependence on K, not a fixed-K tail constant. For t>=16 put K_t=max(1,floor(ln t/(4 ln ln t))); smaller t can be ignored. Then K_t ln[64(1+ln ln(2X))]<=(1/4+o(1))ln t and K_t^3=t^o(1). Consequently the first term of (3) is t^(-7/4+o(1)), summable. We have proved that even the reciprocal sum over all primes with this slowly growing first-power complexity restriction converges. In particular their high-label tail is uniformly small. This argument is a mathematical proof with the inherited absolute sieve input, not extrapolation from a finite prime search.

### 2.2 Explicit growing tuple size and local supply exponent

For sufficiently large t put r_t=floor(sqrt(K_t/2))>=3, B_t=floor(K_t/2). Any prime leaf outside the preceding low-complexity set has >K_t distinct first-power odd factors. Discard all q<=B_t (at most B_t). At least r_t^2 remain. Partition some into r_t disjoint tuples of size r_t. With L_t=X^(1-2/r_t), if none has local capacity >L_t then the leaf admits the light matching in (2). The total mass of such leaves in this band is <=2 X^(-1/r_t). Since r_t=O(sqrt(ln t)), the series over t converges. Outside two exceptional families with uniformly vanishing tails, every sufficiently large prime leaf thus contains I with

    |I|=r_t -> infinity, min q>B_t -> infinity,
    N_I(X)>X^(1-2/r_t), Q_I<=2 X^(2/r_t),
    e_q>=N_I(X)>X^(1-2/r_t), b(q)>N_I(X)/2 for all q in I.     (4)

The product bound follows from (1) for X large (L_t>=2). In particular the actual same-scale joint supplier count is X^(1-o(1)), and the product of the selected growing set of target primes is X^o(1). The lower bound on tuple size is of order sqrt(ln ln s / ln ln ln s); more explicitly r_t~sqrt(ln t/(8 ln ln t)). This does NOT assert all leaves or all split primes have these properties.

To apply to UPN escape, extract a->infinity and stabilize odd component membership C_*; fixed a bounds component count and fixed-count finiteness holds (Subbarao-Warren 1966, Thm4). delta=ln(2/F(C_*))>=0. The path partition and nonprime reciprocal bound from previous reports give for b^2>=H>=3

    sum_{odd x>b^2}1/x <= 2H/(b^2-1)+2 sum_{unsplit leaves s>H}1/(s-1)+2/b.

Split components all exponent>=2; nonprime prime-power leaves have tail <=4/sqrt H up to rounding (split bases at sqrt H). For fixed b the host tail log abundance tends to ln(2/F(C_*<=b^2))>=delta. Compare log by reciprocal mass; first send b->infinity, then H->infinity. Remove the summable exceptional prime-leaf tails of (3) and (2). For every fixed lower cutoff H0, liminf of the reciprocal mass on prime leaves s>H0 satisfying (4) (with t sufficiently large) is at least delta/2. Thus if delta>0, such actual tuples persist with nonvanishing reciprocal mass; not merely a diagonal statement with arbitrarily slow unspecified growth. This is an unconditional necessary condition under the prior proved sieve, not a contradiction or an actual construction of an infinite UPN sequence.

## 3. LTE forces actual large bidirectional exchange across small-base cuts

This is an arithmetic step, distinct from the graph-only capacity bounds of earlier reports. For distinct primes p,r, r odd, and e>=1, if r divides p^e+1, d=ord_r(p) is even and e=(d/2) times an odd integer. Since d|r-1, r does not divide d. LTE gives

    v_r(p^e+1)=v_r(p^(d/2)+1)+v_r(e).

Hence for all such p,r (also when r does not divide p^e+1),

    v_r(p^e+1) ln r <= (r-1)/2 ln p +ln 2+v_r(e)ln r.       (5)

Elementary LTE proof if desired: for odd r and r|z+1, factor z^m+1 at odd m, first handle r-coprime m using the alternating sum modulo r, then binomial expansion shows each odd-r power multiplication raises valuation by 1. Applying to z=p^(d/2) gives (5). Thus for arbitrary finite set J of odd target bases, with p omitted if present,

    prod_{r in J,r!=p} r^v_r(p^e+1) <=2^|J| p^A_J e,
    A_J=sum_{r in J}(r-1)/2.                                (6)

No restrictions on exponent sizes or order ratios.

For real R>=3 let J_R be ALL odd bases <=R in a UPN (including nonsplit). Put W_R=sum_(p in J_R)e_p ln p, E_R=max_(p in J_R)e_p when nonempty. Let L_R be internal direct logarithmic supply, O_R the outgoing logarithmic supply from J_R to odd bases >R, I_R the incoming logarithmic supply from outside J_R (including binary). These measure sums of actual valuation factors in natural logarithms, not optimally rerouted flow. By balance and (6),

    I_R=W_R-L_R=ln D(J_R),
    L_R <= (R^3/2) ln R +R^2 ln 2 +R ln E_R,                (7)
    O_R=W_R-L_R+sum_(p in J_R)ln(1+p^-e_p)
        -sum_(p in J_R) v_2(p^e_p+1)ln 2.                  (8)

In (7) use |J_R|<=R, A_J<=R^2/2, and sum v_r(e) ln r<=ln e. In (8) the abundance sum is in [0,ln2], and each binary valuation contributes at most ln(p+1), since even e gives valuation1, odd e gives v2(p+1). The binary contribution into J_R satisfies by (6) with p=2,e=a

    B_R<= (R^2/2+R)ln2+ln a.                               (9)

On a leaf satisfying (4) choose integer cutoff R_t=2^ceil(3t/r_t). Then eventually Q_I<=2 X^(2/r_t)<=R_t<X. Hence J_R contains I, E_R>=X^(1-2/r_t), W_R>=E_R ln3 and W_R>=N_I(X) ln Q_I. All actual supplier leaves of the tuple lie OUTSIDE J_R, directly supplying at least N_I(X)ln Q_I into it. With R_t=X^o(1), (7) divided by W_R tends to zero uniformly, since R_t^3 ln R_t / E_R = X^(-1+11/r_t+o(1)) ->0, and (ln E_R)/E_R decreases for E_R large. Similarly R_t ln(R_t+1)/W_R->0. It follows that

    L_R=o(W_R),  I_R=(1-o(1))W_R,  O_R=(1-o(1))W_R.          (10)

For every fixed K, W_R/R_t^K->infinity, since W_R>=X^(1-2/r_t)ln3 and R_t^K=X^o(1). Thus positive delta requires a nonvanishing reciprocal mass of prime leaves for which at the explicitly associated subpower cutoff R_t there is **superpolynomial bidirectional actual exchange**, with negligible direct internal supply of the small-base group. It is not enough for large exponents merely to circulate among those small bases. They must supply odd bases outside the small group and get nearly all their own logarithmic mass from outside that group. If ln a=o(W_R), (9) also shows the binary source alone cannot account for more than o(W_R) of their incoming mass; in general ln a need NOT be small, so do not claim this last statement unconditionally. A uniform polynomial bound on the actual incoming or outgoing exchange across ALL such small-base cuts would rule out positive delta, but no such universal bound is proved. This arithmetic refinement does not exclude transport through large components and multiple source/feedback levels.

## 4. Direct finite H2 and sibling exponent exclusions (independent of Sections 1-3)

In exact single-five balance E=(2^a+1)(5^e+1)prod_(p in P)(p+1)=2^(a+1)5^e prod P with distinct ordinary primes outside2,5, every ordinary prime r has exponent one. If prime r!=2,5 divides 5^d+1, it must be an ordinary component for every e=d times a positive odd integer. For a forced ordinary p, every prime factor r!=2,5 of p+1 is likewise forced. Two distinct supplying rows (including source5) to an ordinary prime, or a squared prime divisor of one row, contradict exponent one. Partial factorization suffices: omitted cofactors are never assumed prime. Additionally the merged parent FiveSupport.prime_support theorem says every odd prime of 5^e+1 is 3 or 1 mod3. Its exact statement and proof source re-read. A certified p=2 mod3 dividing 5^d+1 therefore also excludes the entire congruence e=d mod2d. This uses the existing official support theorem, not a new proof of that theorem. Both tests are independent of a, leaf/exception counts, and the parity of e.

### 4.1 Reproducible sieve and independent certificates

`sieve.py` generates primes <=2,000,000 using smallest prime factors; for each p!=2,5 computes order of 5 by repeated prime-factor division of p-1, hence possible half-order d<=5000. For each d<=5000 gather roots with half-order dividing d and odd quotient; test support and ordinary-square/duplicate supply, recursively using exact factorizations of p+1. Retain a seed only if not already covered by an earlier odd-multiple seed. It generates compact `witnesses.json` (not necessary to commit generated data; regenerate with the script). Discovery completeness is NOT a premise for any exclusion. Each witness is trimmed to the finite forced edges needed for a contradiction. `verify.py` independently verifies primality by trial division, all root divisibilities by modular exponentiation, descendant divisibility and forced order, distinct supply rows, and the contradiction. It does not trust factorization or order search for certificate validity. Direct root square check is sufficient for valuation >=2. Source is encoded by parent=0. Every edge is validated at d, hence persists for all odd multiples. For support witnesses it invokes only the prior merged support theorem.

Executed prime sieve: 148931 odd primes excluding5, 2264 half-order bins, 2918 root primes in bins <=5000. 628 certified seed classes (433 support, 195 collision before extras). 370 of their seeds satisfy literal assigned H2 e-side filters. Additional explicit exact certificates:

* d=103: p=(5^103+1)/6=164346021921044126127443451100580464515251340647713125993808110555013021. This p is prime by Pocklington: F=2^2*3*5*7*31*103*409*3061*8467*90271*317731*528667*41540861 divides p-1 and F^2>p (F has 133 bits, p 237). All listed factors prime by trial division; witness a=2 for each prime factor of F satisfies modular power and gcd tests. Every prime divisor r of p must have F dividing r-1; hence r>sqrt(p), proving p prime. Now 3 divides 5^103+1, p divides it, 11 divides p+1, and 3 divides 11+1. Two distinct suppliers of ordinary 3, impossible. Thus e=103 mod206 excluded.
* d=151: prime p=43367201 (trial division), p=2 mod3, and 5^151=-1 mod p (exact modular test). Parent support theorem excludes e=151 mod302.

The extras were discovered with partial factorization (SymPy 1.14) but are independently certified by the standard-library exact replay, with no probable-prime assumption. Larger attempted cofactors at d=62,76,92,106,118,124 etc were not promoted to certificates when incomplete. Total 630 verified seeds, 434 support and 196 collision; no claim all historically novel. Previous 11 certified classes d=43,44,46,52,58,61,67,68,73,74,79 from `parity-charge-four-suppliers-20261210` are kept; their verification not newly rerun in this round, counted separately.

Literal e-side filters (read exact official parent): e>=41, odd e implies e mod6=1, e mod 2d !=d for d in {5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38}; assigned H2 adds 8 not dividing e and 11497,18013,11071 not dividing e. All a-side assumptions kept (not needed for witness). Sibling e divisible8, v2(e) not in {19,23,24,32}, plus same common e-side filters; divisor cardinal bound depends on a, not used to count e candidates.

In 41<=e<=5000 there are 1163 assigned H2 e-side candidates before these certificates; 611 excluded by the 630 verified witnesses (552 not covered). Union with the previously certified 11 classes excludes 629 (534 not covered). The first uncovered after this union include 62,76,92,106,118,124,139,163; not asserted viable, because other prior reductions and untested factors may exclude them. For sibling, 78 candidates, 62 excluded by current witnesses, 16 not covered. These counts are exact enumeration of covered exponents only, not progress percentages and not a finite proof of the original open problem. Every certified congruence also excludes arbitrary large odd multiples, so there is genuine all-size arithmetic pruning. No global novelty claim for the individual classes; targeted comparison with literal filters and the earlier named 11 witnesses only.

## 5. Validation, status and limits

Local Python 3.13.5 standard-library verifier executed twice, byte-identical output in `check.log`: 630 certificates,1277 forced edges,13 Pocklington prime-factor checks; 240 band profiles,4529 progression controls,61318 maximal-light-clique complement controls; 2000 explicitly nonempty relaxed disjoint tuple matchings for product pigeonhole;9983 growing tuple budget controls;36864 LTE inequalities,2380 nonzero LTE exact identities,6400 source product controls,780 actual cuts across five known UPN fixtures. Finite tests of arithmetic/structure, not proof of the all-size sieve or existence/nonexistence by sampling. Some relaxed rows deliberately composite, not actual solutions. In the small actual-prime band profiles no r-disjoint large-product light matching occurred; explicit small-product checks cover the revised simpler argument. `sieve.py` discovery replay separate, `verify.py` checks independently of discovery. Source-class counts involving previous 11 rely on previously verified certificates only. No Lean/Lake executable locally, no new kernel/axiom/official checker/submission, no official child closed. All prior analytic dependencies named; not a full independent archive reproof.

Full-mass case delta=0: reviewed the prior recurring-supplier four-alternative theorem and the concurrent source-character and nested grammar results. No new exclusion of general multiple-ray rational products, unbounded branching or migrating suppliers established. This round's positive-delta necessary conditions do not apply to fixed-alphabet single-five mass-preserving escape automatically. H2 advances separately via concrete unconditional five-exponent exclusions. Remaining objectives: prove impossibility of the superpolynomial cross-base exchanges in (10) for actual UPNs; control mass-preserving infinite recurrence, and obtain universal L/K/a bounds. No complete proof or completion percentage.

Sources: public Erdős #1052 https://www.erdosproblems.com/1052 (search index; direct access blocked this round); exact statement https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean ; official merged reduction https://github.com/lefttosolve2/open-math-agents/pull/169273 ; parent and R2 sources at the above exact blobs; classical fixed-count theorem Subbarao-Warren, Canadian Mathematical Bulletin 9 (1966),147-153, DOI 10.4153/CMB-1966-018-4. Weighted sieve and cut/flow lemmas as cited by immutable report names above. No claim of worldwide priority.
