# Erdős 1052 — persistent source cores and internal divisor-chain charge bounds

2026-12-03 JST. Original H2 remains open. M = paper proof, C = executed exact arithmetic, P = uncompiled Lean candidate, O = open. This report uses divisor chains *inside the source of a single solution*, rather than demanding comparable exponents of different solutions. It therefore constrains genuinely incomparable exponent families. No absolute a bound or numerical completion increase is claimed.

## 0. Target, provenance, and assumptions

Unchanged ID: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. The previous saved reconstruction of the displayed H2 type and the historical official path are copied unchanged into `target_from_log.txt`. The exact parent source and official checker are not mounted. This is not a fresh comparison of the type against the upstream parent. Previously recorded parent blob: `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`; target blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623` at `2e097d213e8b7e4447bcde38f84bdfc2da48dc40`. Prior pinned mathlib manifest revision `0df444a360eaa60ab8c11dca51a86af692955474` (reported v4.33.1). All ten available prior ZIP manifests were read and checked (134 entries; see prior_integrity.txt). The previous nested-divisibility paper's mandatory-leaf and pure-run arguments are inherited below, not newly counted. The new deductions are relative to the accessible material; complete historical novelty cannot be checked against unpublished remote work. No GitHub communication, PR, lease, beat, note, remote update, or recovery check was attempted.

Use the inherited exact normalization (K05/K06) for positive a,e, a finite set P of distinct ordinary primes other than 2,5, and the equation

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P} p.  (E)

Every ordinary prime has exactly one supplier; a supplier is one of the two sources or a larger ordinary prime p via a factor of p+1. Factoring the source and recursively factoring p+1 after removing 2,5 determines the two disjoint complete forests D2,D5. For ordinary p put h_p=v2(p+1), t_p=v5(p+1). Each h_p>=1. Write c=v5(2^a+1), X=c+sum_D2 t_p, Y=sum_D5 h_p. Since v2(5^e+1)=1 for positive e, cancellation gives

    F(S)=prod_{p in S}(p+1)/p,
    F(D2)=5^X/[2^Y(1+2^-a)],
    F(D5)=2^(Y+1)/[5^X(1+5^-e)],
    F(P)=2/[(1+2^-a)(1+5^-e)]<2,
    Y=floor(log2(5^X)),  1<=X<=e,  2X<=Y<=a.

The inequality X>=1 follows because F(D2)>=1 and 1+2^-a>1. These equations are used as inherited consequences of the original unitary-perfect assumptions; no new axiom or modified original H2 is asserted. In particular, e>=41 and 8∤e are not needed for the internal chain estimates, but 8∤e is used when stabilizing the dyadic layer of the five-source exponent.

## 1. Exact internal packets and inherited pure-packet obstruction

For a=b*u with b a power of 2 and u odd, and any d|u, 2^(bd)+1 divides 2^a+1. Let C(d) be the complete ordinary forest descended from that divisor's ordinary roots, and

    W(d)=v5(2^(bd)+1)+sum_{p in C(d)} t_p.

By unique ordinary supply, C(d) is independent of the larger solution in which it is embedded, whenever the divisor occurs in an exact balance. For d|d', C(d)⊆C(d') and W(d)≤W(d')≤X. More precisely, Q=(2^(bd')+1)/(2^(bd)+1) selects the disjoint complete packet C(d')\C(d): distinct ordinary source roots cannot share descendants, and no ordinary prime occurs twice in the full source. This gives a genuine exact cancellation identity Q F(S)=2^H 5^w, where w=W(d')-W(d), H=sum_S h_p. The base exponent bd need NOT correspond to another solution.

For M>=2, odd q>=3, x=2^M and Q=(x^q+1)/(x+1), assume w=0. Then x^(q-1)/2<Q<x^(q-1), and 1<F(S)<2 (Q>1 and pure means Q has no 5-factor). Thus H=M(q-1) and

    F(S)=(1+x^-1)/(1+x^-q).

This is below 1+1/x≤5/4; all pure leaves p=2^h-1 have prime exponent h>M (otherwise a single leaf contributes more than 1+1/x). If h=M+1 is absent, all leaf exponents are odd>=M+2. Choose one child at each internal vertex to partition into disjoint upward paths, with path growth p_next>=2p-1 and path factor at most (p+1)/(p-1) (compare and telescope the geometric lower bound on successive labels). Each distinct pure leaf contributes at most 1/(1-2^(1-h)). The sum of 2^(1-h) over odd h>=M+2 is <=2/(3x). Using prod(1-u_i)>=1-sum u_i, we get F(S)≤3x/(3x-2). But F(S)≥(x^3+x^2)/(x^3+1)>3x/(3x-2), since the cross-product difference is x(x-3)(x+1)>0. Therefore the leaf 2^(M+1)-1 is mandatory; in particular M+1 is an odd prime.

For distinct odd primes r,s the quotients Q_r=(x^r+1)/(x+1) and Q_s=(x^s+1)/(x+1) are coprime. Indeed gcd(x^r+1,x^s+1)=x+1 by Bezout on r,s (their oddness makes the sum of the Bezout coefficients odd); divide the gcd by x+1. This is valid even if r or s divides M. Their complete ordinary packets are disjoint in an exact balance. Hence both cannot be pure, since they would contain the same mandatory leaf. For an entire pure quotient q, this proves q=r^k. The prime-power multiplicity bound inherited from the previous report applies without assuming a balance at M: each intermediate packet must be pure and hence M r^j+1 prime for j=0,...,k-1. With p=M+1 prime, if r≠p then j=p-1 makes M r^j+1 composite. If r=p and k>=2, p'=M r+1 is prime and j=p' makes M r^j+1 a proper multiple of p'. (If k=1 the bound is immediate.) Consequently

    k<=M(M+1)+1.  (P)

These proofs are included to establish the hypotheses of the new internal-divisor arguments, not to count the preceding result again.

## 2. M — greedy charging on the whole odd divisor lattice

Let u=prod_i r_i^k_i, k_i>=1, K=max k_i, N=sum k_i=Omega(u); take K=N=0 for u=1. For every lattice node d|u with at least two active directions r,s (dr|u, ds|u), if M=bd>=2, at least one outgoing edge must have positive charge. Otherwise the two coprime quotient packets would both be pure, contradicting the mandatory leaf in Section 1. The total available charge along ANY increasing divisor chain is at most X, by the exact telescoping W increments. This conclusion involves one full solution and does not require actual solutions at intermediate divisors.

If b>=2, begin at d=1 and choose a positive edge whenever the remaining exponent mass N-Omega(d) exceeds K. At such a node at least two directions are active, because each individual residual exponent is <=K. A positive edge consumes at least one integer unit of charge and decreases the mass by exactly 1. After N-K choices the chain can be completed arbitrarily to u. Thus

    Omega(u)-max_{r|u} v_r(u) <= X.  (A)

If b=1, after the first edge all bases M are odd>=3, and no pure quotient is possible (M+1 would be an even prime >2). Every later edge is charged, giving Omega(a)-1<=X, which also implies (A). The result is independent of b and all prime labels, and applies to any single exact balance, including H2. It is stronger than merely bounding the number of distinct prime factors: all occurrences outside one largest-multiplicity odd prime are bounded. The u=1 case is trivial. The abstract lattice condition is sharp: assign unit weight to each nonzero pure-axis point on every axis except a largest axis, and zero elsewhere; define W(d) as the sum of weights of lower lattice points. Exactly one axis can have zero increments and W(u)-W(1)=N-K, even if K is arbitrarily large. This is an abstract example, not a prime forest or actual balance; it prevents an invalid inference of a bound on K from the local edge property alone.

### 2.1. M — explicit cap on each fixed prime-power divisor

Fix an odd prime r and the dyadic layer b. Consider the internal chain b,b*r,...,b*r^k dividing a in the odd-divisibility sense. At most X of its edges are charged. Between successive charged edges there are pure runs; any pure run starting at M>=2 has length <=M(M+1)+1 by (P). Thus, for b>=2 define

    A_0=b,  A_{i+1}=A_i*r^[A_i(A_i+1)+2].

After each pure run and a following charged edge the exponent is at most the next A_i. Monotonicity of this recurrence gives b*r^k<=A_{X+1}. For b=1 and k>=1 start instead with A_0=r and omit the first edge (this weaker bound still holds). This cap applies irrespective of all other prime factors of a; unlike an inter-solution divisibility theorem, no other full balances are needed. In particular, for a fixed bound B on X, fixed b and any fixed finite prime alphabet, the exponents at every r in the alphabet have explicit finite bounds, so all such a are bounded. The earlier finite-alphabet finiteness observation is not counted as a new unconditional result.

## 3. M — a common small-charge obstruction for both sources, even when X is unbounded

### Binary quotient

For an internal binary quotient with positive charge w, write

    delta=2^[H-M(q-1)] 5^w,
    F(S)=delta*(1+2^-M)/(1+2^(-Mq)).

Suppose w>=1 and M>=3w. Since F(S)>1, delta>1/2. If delta<1, it has the form 5^w/2^n with n>=1 and 2^n<2*5^w<2^(3w+1), hence n<=3w. Therefore delta<=1-2^(-3w). Then

    F(S)<(1-2^(-3w))*(1+2^-M)<=1-2^(-6w)<1,

a contradiction. Delta=1 is impossible by prime factorization. For delta>1 and n>0 its positive integer numerator gap is >=2^-n. Here n<3w since 2^n<5^w<2^(3w); if the dyadic exponent is nonnegative, delta is an integer >1. In either case

    F(S)>1+2^(-3w).  (B)

The strict sign uses q>1. No external Diophantine-approximation theorem is required.

For a fixed positive integer L, in ANY internal divisor chain there are at most 3L edges at bases M<3L. Among the other edges, those with 1<=w<=L have F(S)>1+2^(-3L). Their complete packets are disjoint, so their product <2. Bernoulli's inequality bounds their number by <2^(3L). Edges with w>L number at most floor(X/(L+1)), by total charge. Thus every internal chain has number of positively charged edges bounded above by

    3L+2^(3L)+floor(X/(L+1)).  (Bcap)

Combining with the chain constructed in Section 2 gives the SAME upper bound for Omega(u)-K, and for Omega(a)-1 when a is odd. It improves the linear bound asymptotically and has no dependence on b. For any family with X→∞, divide by X and take limsup at fixed L, then let L grow:

    [Omega(u)-K]/X -> 0, and [Omega(a)-1]/X -> 0 on the odd-a branch.  (Blim)

### Five quotient

Write e=c_e*v, c_e a power of 2 and v odd. A divisor chain within v gives Q=(5^(Mq)+1)/(5^M+1), odd and 1 mod5, Q>1. It has a nonempty ordinary packet S, whose dyadic charge h=sum_S h_p>=1. As ordinary supplies are unique, disjoint packets have total dyadic charge <=Y. With T=sum_S t_p,

    delta=2^h*5^[T-M(q-1)],
    F(S)=delta*(1+5^-M)/(1+5^(-Mq)).

If delta<1 then delta=2^h/5^n, 5^n<2^(h+1) since delta>1/2, so 1-delta>=2^(-(h+1)). When M>=h+1, the source correction 5^-M is strictly smaller than that gap. As in (B), this contradicts F(S)>1. Delta cannot equal 1 since h>=1. If delta>1, its denominator when nontrivial is 5^n<2^h, giving gap >=2^(-(h+1)); integer delta gives the same bound. Hence

    F(S)>1+2^(-(h+1))  whenever M>=h+1.  (F)

All internal five-source edges are positive. A maximal chain has length Omega(v). The same counting argument with threshold M>=L+1 shows

    Omega(v) <= L+1+2^(L+1)+floor(Y/(L+1)).  (Fcap)

Since Y<3X, this proves Omega(v)/X→0 whenever X→∞. In particular, the entire class of divergent families in which a positive proportion of the transfer is accompanied by nondominant odd binary exponent factors or by odd five-exponent factors is excluded. This is a relative asymptotic obstruction, not a bound on X itself or on the sizes of these prime factors. Large single prime factors remain possible at this level.

## 4. M — finite persistent source core in every bounded-X divergent family

A persistent prime or divisor means it belongs to every sufficiently late member of a selected subsequence, not that it occurs merely infinitely often. Given arbitrary a_j→∞, choose a subsequence on which v2(a_j) is either constant or tends to infinity. On a constant layer b=2^v2(a_j), write a_j=b*u_j. By countable diagonal extraction choose a further subsequence on which membership d|u_j stabilizes for each positive odd integer d, and on which membership of each ordinary prime in each forest stabilizes. Define

    D={odd d : d divides u_j eventually}.

D contains 1, is downward closed for divisibility and closed under lcm. Every d∈D has a well-defined complete binary forest C(d) and charge W(d), since its source occurs as a divisor in actual solutions eventually. If D is infinite, it contains a strictly increasing odd-divisibility chain d_0|d_1|... (take lcms of the enumerated members, omitting repetitions). Its finite initial segments embed in a common sufficiently late actual solution, so all the internal-packet conclusions apply even though none of b*d_i need be actual solution exponents. If X_j is bounded, W(d_i) is monotone and bounded, hence eventually constant. All subsequent quotients are pure. Starting at M=b*d_i>=2 after stabilization, every larger chain term divided by M must be a prime power r^k by Section 1, and comparability forces the SAME r. Bound (P) excludes infinitely many distinct terms. This contradiction proves D is finite. Equivalently, the fixed-prime bounds of Section 2.1 and (A) prove the same statement. Let u_0=lcm(D), which belongs to D. Then D is exactly the divisor set of u_0. Every fixed odd prime has its multiplicity eventually equal to v_r(u_0). Consequently

    a_j = M*q_j, M=b*u_0 fixed,
    q_j odd, q_j→∞, gcd(q_j,u_0)=1 eventually,
    least prime factor of q_j →∞.  (Core)

This is not a claim that the q_j are primes. It eliminates even pairwise incomparable families with a growing persistent prime-power divisor, for example exponent patterns b*r^j*s_j (distinct varying primes s_j≠r) at bounded X, without assuming comparability between any two a_j. It does not eliminate a_j=2*q_j with distinct large primes.

For fixed ordinary prime p, let ord_p(2)=2^k*d, d odd. The criterion for p|2^a+1 is k>=1, v2(a)=k-1, d|oddpart(a): an element of even order has the unique order-two power -1 in the prime field. This proves that all persistent ordinary binary *source roots* are exactly the ordinary prime divisors of 2^M+1. The full descendant set C(M/b) is therefore finite. All other source-root labels tend to infinity uniformly in the sense that for each finite cutoff none occur below it eventually. If v2(a_j)→∞, the fixed-order criterion instead gives no persistent ordinary binary root at all. This conclusion is stronger than merely an antichain extraction: it describes the limiting source, rather than only comparing whole exponents.

If X_j=X is fixed after extraction and the core charge W(u_0)=X, then M≠1 (the source at M=1 is 3, with charge zero, whereas X>=1). The entire remaining quotient is pure. Then q_j=r_j^k_j, M even with 2^(M+1)-1 prime, and k_j<=M for all sufficiently late j because r_j→∞ and r_j≠M+1. Moreover removal of the pure quotient gives another exact balance at M with the same e, via the exact ratio in Section 1. It need not satisfy every original H2 congruence exclusion; do not silently assert this. If W(u_0)<X, the missing finite charge remains in packets from escaping roots. Neither branch has been eliminated generally.

## 5. M — all-limit forest alternatives; separation of bounded and unbounded X

Here are precise necessary conditions for *any* divergent family, not only nested families. First, bounded X permits extraction of fixed X and fixed e. To see the latter without any new effective theorem, Y is fixed, |D5|<=Y, and if e_j→∞ then F(D5_j)→2^(Y+1)/5^X. A diagonal subsequence of sets of at most Y primes has finite persistent set, and the escaping primes contribute a factor tending to 1. Its finite ratio cannot equal the displayed rational with denominator divisible by 5, since its denominator is a product of ordinary primes excluding 5. Thus e cannot diverge at fixed X. This rederives the known fixed-X e-finiteness (the prior charged-prefix theorem is effective); it is not a new fixed-X a bound. Fixing e also fixes D5 exactly by deterministic source closure.

For completeness, passage to limits of the full forests is justified uniformly even when there is no vertex-count bound. Partition into upward paths as in Section 1. Above a cutoff B>=3, paths from leaves <=B each contribute reciprocal sum <=2/B; the number of such leaves is <=(1+floor(log2(B+1)))*(1+floor(log5(B+1))). A path starting at a high smooth leaf 2^h5^t-1 has reciprocal sum <=4/(2^h5^t). Distinct leaves have distinct pairs. The sum over all smooth pairs with 2^h5^t>B+1 is at most [2(k+1)+5/4]/(B+1), k=floor(log5(B+1)), by summing the dyadic geometric tails for t<=k and the remaining 5-adic geometric series. Thus the total high-prime reciprocal sum tends uniformly to zero as B grows; use log(1+1/p)<=1/p. This is the prior path-tail method with no new assumed bound on leaves, depth, or labels. It permits multiplication over the diagonal persistent set.

For bounded X, the limit of F(D2_j) is 5^X/2^Y with Y>=1; no finite ordinary-prime set has such an even reduced denominator. Hence the persistent ordinary binary vertex set is INFINITE, though the persistent source-root core from Section 4 is finite (or empty). For any persistent ordinary vertex outside that core, follow its unique ordinary parent, if persistent. A finite terminating chain cannot terminate at a persistent true source root, since that would put the vertex in the core. Instead its last vertex has a parent escaping to infinity: it is not a source root eventually, and no fixed ordinary parent eventually supplies it. The alternative is an infinite strictly increasing prime ray. Each finite terminal has only finitely many descendants (labels strictly decrease). Consequently, if there is no infinite upward ray in the persistent noncore graph, there must be infinitely many distinct escape terminals. This reduces arbitrary bounded-X divergent families to a finite persistent source core plus an infinite residual with one of these two exact forms. It does not show such residuals are impossible. In particular, separate irrationality of single rays is not enough to exclude products of several rays (see previous relaxed multiray witness recorded in the earlier ledger).

For X_j→∞, a_j,e_j→∞ by the exact budgets, and F(P_j)→2. The same uniform-tail argument forces an infinite persistent ordinary-prime set: a nonempty finite set has its largest prime in the reduced denominator (no smaller distinct odd label plus 1 can be divisible by that largest prime), while the empty set has F=1. Stabilize dyadic layers and odd-divisor membership of both exponents; v2(e_j) can be fixed since 8∤e_j. If the binary persistent divisor set is infinite at a fixed dyadic layer, W(d) cannot be bounded on an increasing cofinal chain by the pure-run argument. Moreover (Bcap) implies for every L that only finitely many *positive* charge increments on that chain are <=L; the positive increments must tend to infinity, and every zero run is finite. This is stronger than assuming bounded increments only between actual solutions. If the five persistent divisor set is infinite, (Fcap)'s packet argument likewise bounds the number of increments <=L on any such chain, and its positive dyadic increments tend to infinity. Both statements concern packets embedded in actual full solutions, not an arbitrary profinite power series. If both source-root cores are finite (including an empty binary core when v2(a_j)→∞), their descendants are finite, so the infinite residual forces an infinite ray or infinitely many escape terminals on at least one side. The cases with infinite persistent cores carrying unbounded charges, and the finite-core infinite-residual cases, are OPEN. In particular X_j→∞ is not ruled out.

## 6. C — executed arithmetic; P — Lean scope

`bash RUN.sh` actually executed both standard-library Python implementations. They use independent lattice aggregation (direct lower-set sums vs zeta transform) and greedy path vs dynamic longest-positive-path verification; independent quotient calculations (closed form vs alternating sums), integer gap computations, order conditions and factorization routines. Output JSON is byte-identical. Counts: 74,576 abstract binary weight assignments on seven finite grids, 25,076 satisfying the necessary local edge constraint; in every grid the extremal budget was N-K. 474 binary quotient normalizations, 395 coprime packets, 4,428 small positive binary-charge gaps, 1,760 five-source gap controls, 38,000 root-order congruences, 5 exact small binary closure controls satisfying F<2 and 5 internal edges. These are regression checks of the elementary ingredients and demonstrate the abstract edge-bound limitation; they are NOT a finite search for a universal solution or a claim that all tested source closures extend to unitary perfect numbers. The infinite arguments above are mathematical proofs, not statistical inference from these checks.

`PersistentCoreArithmetic.lean` is an auxiliary file with four candidate declarations (normalized gap, general charged-descent induction, bounded-monotone stabilization, small/large charge count) and four axiom-report commands. It contains no declaration of H2 and does not attempt to make an unproved forest theorem a new axiom. No Lean, Lake, Elan, pinned dependency workspace, or official checker is available locally; no compile or new axiom audit, no kernel acceptance, no official checker acceptance. The target type was copied from the previous recovered display, not freshly verified against upstream. The exact UCRT64 procedure and dependency information are in UCRT64.md. The entire official one-file proof remains unavailable until the open structural alternatives are eliminated and all mathematical arguments are integrated with the unchanged official hypotheses.

## 7. O — next obligations

The central gap is now stated as a finite persistent source core plus an infinite residual for bounded X, or unbounded persistent core charges / infinite residuals for unbounded X. In the finite-core case, all noncore true source roots must have multiplicative orders whose odd part has a prime divisor tending to infinity, or dyadic order tending to infinity when v2(a_j) grows. The actual prime-supply equations of the escaping parents must be used to rule out those limits. In the unbounded-core case, (Blim) and (Fcap) exclude certain distributions of exponent factors but do not bound their sizes, and the new charge-count estimates do not contradict arbitrarily large individual charge increments. No claim of universal a bound or higher completion rate. Do not expand a finite multiplier alphabet or residue sieve merely to obtain additional lower bounds. The new files are local, unpublished and not submitted; assignment, lease, frequency and official target unchanged.

## Sources

- Previous saved `erdos1052_nested_divisibility_20261203.zip` (Sections 1–2: inherited mandatory leaf and pure multiplicity lemma; earlier inter-solution chain argument). The previous full source and six earlier reports are in the local ZIPs listed in prior_integrity.txt. SHA256 verification is an integrity check, not proof verification.
- S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf (path product method, not a proof of H2). The elementary path comparison was rederived here. This source was used only for mathematical context; no remote repository access occurred.
- Historical parent reference https://github.com/lefttosolve2/open-math-agents/pull/42923 and pinned target https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/target_H2.txt (both not fetched in this run).
