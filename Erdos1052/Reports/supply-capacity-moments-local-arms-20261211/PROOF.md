# Supply-capacity moments, mandatory low suppliers, and local two-arm alternatives

2026-12-11 JST. M/C/O: paper-level deductions, exact finite regressions; not an official proof of an open node. Read research main `0ea963ed04cd5577b1ee5c991c71ead5a73c5663` (previous two-bad-arms-split-compactness report). Current shared ledger blob `a275a8ead420541796d7b8c0b25249f488fe7540`, workflow `50241f43dc1e7f004d3bf5712e47526da3b121a0`, verification `fee1ace03945d460fdcefe86e70a28de4395f539`. Fresh official R2 Contents request returned HTTP 429; no repeated connector calls or remote write in this round. Exact official predicates previously read from parent `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8` and R2 `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`. Assigned ID `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`, its `.R2.H1` / `.R2.H2`, sibling `.R3.H1` (same ancestor), and root `Erdos1052.erdos_1052`. Results on single-five balance are broader than the literal domain; neither e parity nor original congruence assumptions are changed. No full archive, competing PR or current lease audit.

Dependencies (research paths relative to Erdos1052/Reports, as read from the above research main): `two-bad-arms-split-compactness-20261210/PROOF.md` (blob 8cccc66f9eb9a706eb1bd2c0f14c3bac1894e0ca), `mixed-leaf-frontier-20261210/PROOF.md` B/C (effective bounded-odd-factor-complexity sieve), `split-supply-20261210/PROOF.md` (pure odd prime-power forest gap), `two-arm-bands-20261209/PROOF.md` (single-prime-ray irrationality), `recurrent-cycle-translation-20261210/PROOF.md` (four-height CRT certificate). Prior proof/certificate dependencies are not independently fully rerun or Lean-certified this round. New results below are conditional on correctness of those explicit prior lemmas wherever invoked, not on unproved extra number-theoretic conjectures. Section 1 is elementary and independent of them.

## 1. Capacity AM-GM theorem (all unitary perfect numbers)

Write the canonical prime-power components of a UPN n as x=p^e with distinct prime bases. Exact balance is prod(x+1)=2 prod x. The binary component is 2^a, a>=1. An odd base q is split when at least two distinct component numerators x+1 are divisible by q. Write S for the split bases, and U for the odd components of all other bases, INCLUDING unsplit repeated prime powers. Each unsplit base receives its entire positive exponent from a unique supplier; if the supplier is odd unsplit, draw its child edge to the entire supplied component. This is a forest with y-1>=2(x-1) for parent y and child x. Every leaf s has s+1=2^h prod_{q in S}q^w_q, h>=1. In what follows a prime leaf means a leaf whose label is itself prime, not a higher prime power.

For q in S let N_q be the number of distinct prime leaves s for which q divides s+1. The exact q-valuation equation gives N_q<=e_q. For ANY subset G of S, real B>=2 and integer r>=1 let L(G,B,r) denote the prime leaves with at least r distinct factors in G exceeding B. Then

    sum_{s in L(G,B,r)} 1/(s-1)
       <= (1/r) sum_{q in G,q>B} N_q/q^r
       <= (1/r) sum_{q in G,q>B} e_q/q^r.                 (1)

Proof: for each selected leaf choose r distinct factors q_1,...,q_r in the required range. Set P=prod q_i>=3. Then s+1>=2P, so s-1>=P. AM-GM on the r positive numbers q_i^(-r) gives 1/P<=(1/r)sum q_i^(-r). Sum these inequalities and use the incidence capacity N_q. Choices can vary by leaf; no disjointness of its factor sets is needed. All sums are finite in an actual UPN. This is an upper bound, not a leaf count or a charge-width bound.

## 2. Uniform tails from bounded capacity moments; polynomial envelope with moving exceptions

Fix a family of actual UPNs. Suppose for some fixed integer k>=1, J>=0, and constant C<infinity, each n has a set E(n) of at most J exceptional split bases, with

    sum_{q in S(n) minus E(n)} N_q/q^k <= C.             (2)

Neither the exceptional primes themselves nor their capacities have to be bounded. No bound on |S|, the number or exponents of unsplit repeats, the full split harmonic sum, or the number of leaves is assumed. An exponent-moment bound in (2) with e_q instead of N_q suffices.

Then the reciprocal tail of ALL odd prime-power components tends uniformly to zero:

    lim_{M->infinity} sup_n sum_{odd component x>M} 1/x = 0.       (3)

Proof: given B>=2, take r=k+1 and K=floor(B)+J+r-1. For any prime leaf with c(s)=omega(oddpart(s+1))>K, at least r distinct split factors belong to S minus E and exceed B. By (1), the total mass 1/(s-1) of these leaves is <=C/(r B). Choose B large first. For prime leaves with c(s)<=K and s>=2^j, the inherited sieve gives a universal bound

    E_K(j)=D_K/sqrt(j)+1344*2^(-j/8),
    D_K=24*(2^(7K+22)*K^3)*(2K)^(K-1),

which tends to zero for fixed K. No assumption about the number of split primes enters this sieve. Nonprime prime-power leaves have a universal tail: above b^2, sum 1/x<=2/b (at most b bases <=b, each x>b^2, and larger bases use x>=p^2); hence sum 1/(x-1)<=4/b. Thus the reciprocal mass of leaves above a cutoff H tends uniformly to zero. Partition U into paths by choosing one child per nonleaf. Each upward path grows at least by x-1 doubling. For any integer H>=3 and square M=b^2>=H,

    sum_{odd component x>M}1/x
      <= 2H/(M-1) + 2 sum_{leaf s>H}1/(s-1) + 2/b.     (4)

The first term pays for at most H low-leaf paths, the second all high-leaf paths, the third the split components (all with exponent>=2). First choose H large and then b large. All choices are effective in the constants and sieve. This proves (3).

Corollary 2a. For arbitrary fixed real d>=0 and C0<infinity, it suffices that N_q<=C0*q^d for all but at most J moving split bases; in particular e_q<=C0*q^d suffices there. Round d up to an integer d0 and take k=d0+2: the moment of the good bases is <=C0 sum_{m>=3}1/m^2<C0. This is a different sufficient criterion than bounded split harmonic t: it permits unbounded harmonic mass. It improves the scope of earlier subpolynomial exponent-envelope work (moving-root-sieve-20261209, concerning minimum repeated base) by allowing polynomial capacities, only split bases, and finitely many exceptional split bases. No claim that either criterion is proved for every actual UPN.

Corollary 2b. Under (2), any infinite family has a subsequence a->infinity (fixed component count finiteness and v2 balance), and diagonalize odd component membership. The recurring set C_* has F(C_*)=prod(1+1/x)=2 by (3). It is infinite, because finite C_* would eventually coexist with the positive binary factor and produce abundance>2. Thus bounded pairwise overlap of odd component values implies finiteness under (2): choose arbitrarily many fixed recurring components and find two family members containing all of them, contradicting the overlap bound. This removes the previous necessity of assuming bounded t for this sufficient condition, but does not supply overlap bounds for real UPN families.

## 3. Positive escaped mass forces arbitrarily high moments and many superpolynomial actual leaf capacities

Take any sequence of distinct UPNs with a->infinity and diagonalized membership of odd component values; C_* is the recurring set. Write delta=log(2/F(C_*))>=0. Assume delta>0. We rederive the preceding report's escaped-mass inequality to specify all quantifiers. At fixed M, the logarithm of the product over odd components >M tends to log(2/F(C_* intersect [1,M]))>=delta. Bound it by the reciprocal sum and use (4) with H large and M=b^2>=H. For each fixed K>=1, the prime leaves of c(s)<=K above H have uniformly vanishing mass by the sieve; all nonprime leaves do likewise by their square-tail bound. Send M to infinity through squares, then H to infinity. This gives, for EVERY fixed B>=2 and K>=1,

    liminf_j sum_{prime leaves s>B, c(s)>K} 1/(s-1) >= delta/2.   (5)

For every fixed integer k>=1, every B0>=2, and r=k+1, use K=floor(B)+r-1 at any B>=B0 in (5). Equation (1) yields

    liminf_j sum_{q>B} N_q/q^k >= r B delta/2.

Taking B arbitrarily large proves

    sum_{q>B0} N_q/q^k -> infinity                           (6)

for every fixed k and B0. Even the incidence moment (not just exponent moment) must escape on EVERY fixed upper tail. Removing any bounded number J of moving bases cannot prevent the divergence, by choosing K=floor(B)+J+r-1 in the same argument.

Stronger localized conclusion: fix d>=0, C0>0, integer m>=1 and B0>=2. In member j call q bad if N_q>C0*q^d. Then

    liminf_j sum_{prime leaves s>B0 with at least m distinct
                 bad split factors q>B0 dividing s+1} 1/(s-1)
        >= delta/2.                                      (7)

Proof: fix any H>=max(B0,3), r=ceil(d)+2, K=floor(H)+r+m-2 (increase to at least 1). A leaf s>H with c(s)>K either has at least m bad factors q>H or at least r good factors q>H. The latter mass is <=(C0/r)sum_{integer q>H}q^(d-r)<=C0/[r floor(H)], by (1) restricted to good q. Apply (5) and let H grow without bound. The mass of the former set is bounded by the left-hand set in (7), proving the claim. In particular for every fixed polynomial envelope the number of split bases that violate it tends to infinity. This is stronger than a lower bound on the total split count: the high-capacity bases must actually supply many prime leaves, and arbitrarily many distinct such bases must coexist in each of a positive-mass collection of leaves. In particular the same conclusions with e_q in place of N_q follow by N_q<=e_q. No claim that positive delta is universal.

## 4. Mandatory low supplier and a fixed positive gap when all split suppliers escape

Use the inherited all-size pure distinct-base odd prime-power forest gap lambda=2-2^(-35) from split-supply-20261210/PROOF.md. A pure forest contains every maximal odd prime-power factor of each successor as a child with unique supply; its abundance F<2 implies F<lambda. This is a prior mathematical proof with an exact finite certificate and an infinite-tail estimate, not a new kernel verification.

For an actual UPN and cutoff M, suppose no odd component x<=M has x+1 divisible by any split base. Then ALL odd components <=M form a pure forest (split components may occur as roots). Indeed each odd successor factor in this prefix is unsplit, so its entire canonical prime power is supplied by the row and is strictly smaller than the parent. Unique supply and distinct bases hold. Every such prefix has F<2 by the binary factor; hence F(prefix)<lambda. Define the minimum odd split supplier as min{x odd component : q|x+1 for some q in S}, with +infinity if the set is empty.

Theorem 4a. In any sequence a->infinity whose minimum odd split supplier tends to infinity, every diagonal limit C_* satisfies F(C_*)<=lambda and delta>=log(2/lambda)>2^(-36). For each fixed cutoff M, eventually the prefix is pure and converges exactly to the recurrent prefix. Take the supremum over cutoffs. Thus such a sequence cannot realize the mass-preserving branch even if t is unbounded and small split bases persist. If min S->infinity, the minimum supplier also tends to infinity (a fixed row has fixed successor factors); this is an immediate special case. The resulting positive delta permits (6) and (7), with delta/2>2^(-37). No necessity of min S escaping for the general positive-mass-loss branch.

Theorem 4b. Under the capacity-moment condition (2), a computable R=R(k,J,C) bounds the minimum odd split supplier of EVERY actual UPN with a>=37. In (3)-(4) choose cutoffs making sum_{x>R}1/x<2^(-41) (or use the explicit choices below). Then F(odd)-F(prefix)<=2 sum_{x>R}1/x<2^(-40), but F(odd)=2/(1+2^(-a))>=2-2^(-36) for a>=37, and lambda=2-2^(-35). Absence of a split supplier in the prefix gives F(prefix)<lambda, a gap >=2^(-36), contradiction. This proves a uniform bound on a genuine supplier component under an explicit family hypothesis, not just on a split base.

For an explicit algorithm choose integer B>=2 such that C/[(k+1)B]<=2^(-45), K=B+J+k. Choose an even j>=2 such that E_K(j)<=2^(-45) and 4/2^(j/2)<=2^(-45), and H=2^j. Section 2 gives leaf mass above H <=3*2^(-45). Choose b with b^2>=H, 2H/(b^2-1)<=2^(-45), 2/b<=2^(-45); R=b^2. Equation (4) yields tail <=8*2^(-45)=2^(-42). All choices are computable with integer/rational conservative bounds; constants are enormous, not evaluated. For example choose j even with j>=(2^46 D_K)^2 and j>=456 to ensure the two terms of E_K sum <=2^(-45). No bounded-search assumption on actual solutions.

For a<=36, a split base if present is <=2^a+1 by reachability from 2 and decrease of full unsplit prime-power values until the first split base. Proof of reachability: for a proper forward-reachable set of components containing 2, its numerator product divides 2 times its component product by the exact valuations. The quotient would be an integer strictly between 1 and 2, impossible. Hence under (2), for ALL n with S nonempty, min S<=max(R+1,2^36+1). This holds in particular for polynomial capacities with J arbitrary moving exceptions, regardless of total split count or harmonic mass, and allows unlimited unsplit exponents. This is not a uniform upper bound on a or max S. For S empty and a>=37, the pure gap already contradicts exact abundance.

## 5. Effective local two-arm alternative with NO global leaf bound (single-five, both official siblings)

Write E: (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p with P distinct odd primes excluding5, a,e>=1. Use actual ordinary forest. For unary row p+1=m*q let A be the allowed multiplier set from the previous report: exact 2 or even positive m congruent to 8,128,512 modulo Q, Q=product(3,5,7,11,13,19,23,59,67,127,8191,745988807). Bad means outside A, a subset of official K. A two-arm witness at B,J consists of two leaf-starting ascending sections that are pairwise incomparable across sections, each containing >=J bad unary vertices >B. Incomparability refers to actual descendant relation, not just disjointness. The earlier theorem required L<=L0 globally. We remove that requirement and replace it by a local alternative.

Theorem 5. For any fixed L0>=0, B>=3 and J>=1 there exist computable integers A0,C such that EVERY E with a>=A0 has either
  (i) at least L0+1 distinct genuine leaves with labels <=C, OR
  (ii) a two-arm witness at B,J with all labels <=C.
There is no global restriction on L, K, X, e, branching or depth.

Proof: all finite intrinsic single-five forests, even without source equations, have uniform reciprocal tails independent of size/leaf count. Partition into leaf-started paths. Leaves s have s+1=2^h5^w. Sum over all h>=1,w>=0 of (2^h5^w)^(-1/2)<6. Thus #leaves<=M is <=6 sqrt(M+1); at even M each low-leaf path contributes <=2/M above M. High-leaf paths contribute at most 4/(s+1), whose total is <=24/sqrt(M) by the same geometric-series bound. In total sum_{p>M}1/p<=64/sqrt(M) for M>=2, and when F<2 the abundance tail loss is <=128/sqrt(M). Let M=2^(2m), R_m=128/2^m.

For rational 1<T<=2 enumerate all downward-closed prime subsets with labels<=M, exact 2,5 rows, unique parent, at most L0 leaves, no two-arm witness, F<T and T-F<=2 R_m. If survivors exist for every m, diagonalize membership. Uniform tails give F(limit)=T. Finite limit impossible because its factors eventually coexist with F<T. Every fixed vertex's finite descendant tree is intrinsic and hence stable; at most L0 genuine leaves persist. Each vertex has a leaf descendant, and a forest with finitely many leaves has finitely many branches (apply branch count bound on each downward prefix). There must be at least two incomparable infinite tails. Otherwise exactly one infinite tail remains after a finite set of factors, whose abundance is irrational by the prior arbitrary-even-multiplier path theorem, contradicting rational T. Each infinite tail has infinitely many bad edges, because an eventually allowed path has only finitely many strict edges by the prior CRT certificate and an all-2 suffix is impossible by modular return at the starting prime. Extend both infinite tails down to genuine leaves; their chains are mutually incomparable (a shared comparison would force the unique upward chains to merge). Pick finite sections with J bad labels>B; they persist in late survivors, contradiction. Thus the finite enumeration terminates for some m (no numerical execution of this potentially huge search claimed).

If a full intrinsic forest has <=L0 leaves below that M and no witness below M, its prefix is among the tested intrinsic forests except the gap condition. Leaves in a downward prefix are genuine, and ancestor comparisons of fixed vertices agree with the full forest. With F(full)<T, prefix gap >2 R_m and abundance tail loss <=R_m imply F(full)<T-R_m. For actual E, F(P)=2/[(1+2^(-a))(1+5^(-e))]. Use T=2 for both a,e large, and T_e=2/(1+5^(-e)) for the finitely many remaining e. Taking the maximum of computed cutoffs and thresholds proves the alternative. Both e parities and sibling 8|e are covered. L0=0 is included (finite empty limit cannot have T>1).

Corollary 5a. Let g(a)->infinity be any function (not required computable for this qualitative corollary). Fix L0,J0. The family of E for which at most L0 leaves have labels <=g(a) and at most J0 bad unary vertices with labels <=g(a) lie outside SOME one ancestor chain is finite. Choose J=J0+1 and fixed B=3. For sufficiently large a, g(a)>=C. Neither branch of Theorem 5 can hold; a chain can intersect at most one of two mutually incomparable sections. Contradiction; bounded a gives bounded component count and classical finiteness. Thus the TOTAL number of leaves and TOTAL off-chain exception count above g(a) may be unbounded; they need only be bounded locally below a growing cutoff. This is stronger than the previous global-L/global-off-chain sufficient condition. No proof that all actual E obey these local bounds.

## 6. General local trichotomy under ANY uniform component-tail criterion

Let a family of UPNs have uniform odd-component tails (3), for example from (2), the earlier bounded split harmonic, or the earlier bounded prime-leaf complexity criterion. Fix L0,S0>=0, B>=3 and J>=1. There exist finite A0,C such that any family member with a>=A0 has at least L0+1 unsplit leaves <=C, OR at least S0+1 split COMPONENT values <=C, OR a two-arm witness as in Theorem 5 in the distinct-base unsplit prime-power forest. This is qualitative for general tail criteria; no effective general enumeration claimed.

Otherwise choose a divergent sequence with neither alternative at cutoffs tending to infinity; diagonalize each base's status absent/unsplit/split and membership of each odd component value. If x is a fixed recurring unsplit component, its children stabilize, since any unsplit divisor of x+1 receives its entire exponent in that row; all these child prime-power values are fixed and smaller than x. Thus the limit unsplit forest has <=L0 leaves and fixed descendant closure, while the recurring split component set is finite (<=S0). Uniform tails imply full recurring odd abundance 2, so the unsplit limit has rational abundance 2/F(recurring split components) and infinite support. The single-ray irrationality theorem extends to distinct-base prime powers as in the previous report: for x_i=m_i x_(i-1)-1, M_i=prod m_j, t=lim x_i/M_i; if rational A/D then 0<z_i=D x_i-A M_i<D and m_i<2D (an all-2 tail violates distinct bases by modular return). Eventually all multipliers are supported on a fixed finite prime set H. Distinct bases imply that late x_i are coprime to H. For every q in H, v_q(z_i)=v_q(D) eventually. Strip the fixed H-part; u_next+d=m_i u has unique predecessor by stripping the H-part, so a finite-state infinite walk is eventually periodic. The periodic affine composition returns zero modulo a sufficiently late starting base outside H, impossible. The path abundance is irrational. The inherited CRT theorem also holds for distinct-base prime powers. Therefore two incomparable infinite tails each contain infinitely many bad unary vertices; finite witness sections persist, contradiction. All conclusions are conditional on the uniform-tail class, not a proof that general UPNs form such a class.

Corollary: bounded LOCAL counts of split component values, leaves and off-one-chain bad unary vertices below any g(a)->infinity suffice for finiteness in such a class, without bounded global split count, leaf count or exception count. This generalizes the preceding report's global concentration criterion. No universal bound on these local counts has been shown.

## 7. Scope and remaining obligations

Section 1 is an unconditional all-UPN capacity inequality. Sections 2, 4b, 5a, 6 give new sufficient criteria and bounds under the stated family hypotheses. Sections 3 and 4a are unconditional implications for actual divergent sequences with specified limit behavior; they exclude the mass-preserving branch whenever all low split suppliers disappear, but do NOT exclude the positive-mass-loss branch itself. No universal polynomial capacity envelope, capacity moment, overlap bound, L bound, K bound, a or e bound is proved. The official H2 and both children, 8|e sibling and root #1052 remain unresolved. The hard remaining H2 case includes arbitrarily many recurring low leaves, or at least two mutually incomparable nonallowed rays; no assumption of bounded X is justified. General positive mass loss would require many actual superpolynomial leaf capacities, even above every fixed prime cutoff; full mass with recurring low split suppliers remains open.

Exact regression `check.py` and log verify finite arithmetic, known UPN valuations/forest identities, local prime leaf capacity, artificial smooth leaf configurations, and two-arm combinatorics. Not a proof by sampling, no actual H2 witnesses. Lean/Lake not installed in local environment; no Lean kernel, axiom or official checker verification, no new submission, no new official node. No worldwide novelty claim. Official public status: https://www.erdosproblems.com/1052 and https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean. Classical fixed-component finiteness: Subbarao-Warren (1966), Canadian Mathematical Bulletin 9, 147-153, DOI 10.4153/CMB-1966-018-4; elementary diagonal proof also in prior reports. Relevant irrationality literature: Hancl-Kolouch (2011), DOI 10.1017/S0004972711002309 concerns infinite products under rapid-growth assumptions; not used to claim general multi-ray irrationality. Erdős #257 concerns reciprocal SUMS, not products; no result from that problem is used here.
