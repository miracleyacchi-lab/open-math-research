# Erdős 1052 — no bounded-transfer odd-divisibility ascent, and a two-source separation theorem

2026-12-03 JST. **Original H2 remains open.** M = paper proof, C = exact executed arithmetic, P = uncompiled Lean candidate, O = open. This is a structural obstruction to infinite sequences of actual solutions, not a lower-bound or exponent-sieve campaign, and not an absolute upper bound over all solutions. No numerical completion percentage is increased.

## 0. Offline provenance and unchanged target

Original ID: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. The user requested no GitHub communication. No API, fetch, push, PR, remote ledger update, lease/beat/note, or checker-network operation was attempted. We recovered the displayed H2 type and historical notes from the saved user log `貼り付けたテキスト（1）(20261129-232651).txt` (lines 1–25). Some Unicode is corrupted in the saved output; `target_from_log.txt` restores the mathematical symbols for comparison, not as a byte-exact substitute for the pinned parent. Parent and target SHA references are previous evidence only. The exact original checker and parent source are not available in this runtime; no claim of a fresh parent build or current official status is made. The prior triple-quotient, multiscale, pure-half and two-charge archives were read and their SHA256 manifests checked (see `prior_integrity.txt`). Existing results are not counted again. The new proof is relative to the accessible earlier material, not a claim of complete historical novelty.

The inherited K05/K06 normalized equation for positive integers a,e and a finite set P of distinct ordinary primes (excluding 2,5) is

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P}p.   (E)

The H2 target assumes e>=41, 8 does not divide e, and additional congruence restrictions. The results below use (E), positive a,e, and, when a base M is needed, M>=2. They therefore apply to H2 without modifying its hypotheses. Indeed v2(5^e+1)=1 and the total sum of h=v2(p+1) equals a. If a=1 then 3 divides the binary source, so 3 belongs to P and already costs h=2, a contradiction. The additional parent restrictions are not needed in the new theorems. A smaller solution obtained by compression is asserted to satisfy (E), not automatically every parent congruence assumption.

Every ordinary prime has exactly one supplier in (E). Its supplier is either one of the two sources or an ordinary parent p with q|p+1. Such edges strictly descend. Consequently D2 and D5 are the full disjoint descendant forests rooted at the ordinary primes dividing 2^a+1 and 5^e+1. Their vertex sets are determined by the respective integer sources, not by any choice of the opposite source. Write h_p=v2(p+1)>=1, t_p=v5(p+1)>=0, c=v5(2^a+1), X=c+sum_{D2}t_p and Y=sum_{D5}h_p. Put F(S)=prod_{p in S}(1+1/p). Cancelling every ordinary child with its unique supplier gives

    F(D2)=5^X/[2^Y(1+2^-a)],
    F(D5)=2^(Y+1)/[5^X(1+5^-e)],
    F(P)=2/[(1+2^-a)(1+5^-e)]<2.

Because F(D2),F(D5)>=1, we have X>=1, 2^Y<5^X<2^(Y+1), Y=floor(X log2(5)), 2X<=Y<=a, and X<=e. The last assertion follows from the five-adic equation e=X+sum_{D5}t_p. No upper bound on X, e, forest depth, leaf count, or vertex count is assumed.

## 1. M — mandatory Mersenne leaf for an arbitrary pure odd quotient

Let a=Mq with M>=2 and odd integer q>=3. Write x=2^M and Q=(x^q+1)/(x+1). Q divides the binary source. A pure quotient means v5(Q)=0 and t_p=0 for EVERY ordinary descendant of the roots of Q. This is stronger than merely saying Q is coprime to 5; all descendants must be included. Denote this complete packet by S. Unique ordinary supply means it is disjoint from the rest of the source forest. With H=sum_S h, its telescoping identity is Q F(S)=2^H. Since Q>1 there is an ordinary root, so 1<F(S)<2. And

    x^(q-1)/2 < Q < x^(q-1).

Hence H=(q-1)M, the unique power of two in (Q,2Q), and exactly

    F(S)=(1+1/x)/(1+1/x^q).                                      (1)

This lies below 1+1/x<=5/4<4/3, so 3 cannot occur anywhere in S. Every pure leaf is a Mersenne prime p=2^h-1; h must itself be prime, and here h is odd>=3. Its ratio is at least 1/(1-2^-h); if h<=M this exceeds 1+1/x, impossible. Thus h>M.

**Claim: S must contain the leaf 2^(M+1)-1.** To prove it, suppose that no leaf has h=M+1. Partition the complete forest into disjoint upward paths by selecting one ordinary child at every internal vertex. Every path starts at a genuine leaf, since each vertex has at most one ordinary parent. Along a path from p, successive labels satisfy p_{j+1}>=2p_j-1, hence p_j>=1+2^j(p-1). Comparing factors term by term and telescoping gives a path product <=(p+1)/(p-1). Thus for a pure leaf with exponent h, the whole path costs at most 1/(1-2^(1-h)). Each h occurs at most once by distinctness of prime labels. If h=M+1 is absent then all leaf exponents are odd>=M+2. The total of 2^(1-h) over all such h is <=(2/3)2^-M. Using prod(1-u_i)>=1-sum(u_i) for any finite sequence with 0<=u_i<1,

    F(S)<=1/(1-2/(3x))=3x/(3x-2).                               (2)

But q>=3 and x>=4 give

    F(S)>=(x^3+x^2)/(x^3+1)>3x/(3x-2).

For the last strict inequality cross multiplication yields the positive difference x(x-3)(x+1). This contradicts (2). The claim is proved for every q and M in the stated range, with no upper bound on the pure forest's size, depth or branch count. In particular M must be even, M+1 must be prime, and 2^(M+1)-1 must be prime. The pure-triple-quotient argument in earlier work used a one-leaf classification at q=3; this argument does not assume one leaf and works for composite q as well. The basic path bound is inherited from Graham's method; no new claim about existence of infinitely many Mersenne primes is made.

## 2. M — all-size compression and prime-power rigidity

### 2.1. Exact compression (not just an inequality)

If the pure quotient above occurs in a solution of (E), remove its entire ordinary packet S and replace the dyadic exponent a by M. Equation (1) and the global product identity give

    F(P\S)=F(P)/F(S)=2/[(1+2^-M)(1+5^-e)].

Therefore (M,e,P\S) is another exact balance (E), with the SAME e. In this compressed balance the five-source forest is unchanged and the binary transfer X is unchanged. This is an exact descending operation, not a heuristic comparison of abundances. If M=1, the same normalization and compression formula would yield a=1 in a positive balance, impossible as above. In particular such a pure quotient cannot originate at M=1 in H2. If independently known bounds exclude the compressed base for a particular e, they exclude the entire pure extension class, irrespective of q. One must not assume the compressed base satisfies the original H2's additional explicit congruence hypotheses unless these are independently established for it.

### 2.2. An entire quotient containing two distinct primes cannot be pure

Suppose distinct odd primes r,s divide q. Then Q_r=(2^(Mr)+1)/(2^M+1) and Q_s=(2^(Ms)+1)/(2^M+1) both divide Q. They are coprime: for odd coprime r,s, gcd(x^r+1,x^s+1)=x+1. To see the reverse inclusion, for a common divisor d, x is invertible modulo d and x^r=x^s=-1; choose integers u,v with ur+vs=1, whose sum u+v is odd since r,s are odd. Thus x=(-1)^(u+v)=-1 mod d. Divide by x+1 to get gcd(Q_r,Q_s)=1. Under (E), their full ordinary descendant packets are disjoint by unique supply. Both would be pure. Section 1 forces the same ordinary prime 2^(M+1)-1 into both, a contradiction.

It follows that **q=r^k for a single odd prime r and integer k>=1**. This is a statement about the full quotient and all its factors, not a finite residue filter.

### 2.3. An effective bound on the multiplicity k, independent of r

For each j=0,...,k-1 the quotient from M r^j to M r^(j+1) divides Q and its complete packet is pure. Apply Section 1 with base M r^j. Therefore ALL integers M r^j+1 in that range are prime (indeed Mersenne-prime exponents). Put p=M+1, which is prime.

* If r!=p, Fermat's little theorem gives r^(p-1)=1 mod p. The integer M r^(p-1)+1 is divisible by p and strictly larger than p. Hence j=p-1 cannot be in 0,...,k-1, so k<=p-1=M. More sharply k<=ord_p(r), if its order is used.
* If r=p and k>=2, p'=M r+1 must be prime. Since r and p' are coprime, r^(p'-1)=1 mod p'. At j=p', M r^j+1 is divisible by p' and strictly greater than p'. Therefore k<=p'=M(M+1)+1. If k=1 the same inequality is immediate. When p' is composite, k>=2 is already impossible.

In both cases

    k <= M(M+1)+1.                                               (3)

No bound on the prime r itself follows. For any fixed base M and fixed upper bound R on r this gives the direct, explicit all-range cap a<=M R^[M(M+1)+1]. It is not an unconditional cap for arbitrary r or M.

## 3. M — exclude every odd-divisibility ascent with bounded X

Take two actual solutions, not necessarily with the same e, and suppose a'=a q with q odd>=3. Since 2^a+1 divides 2^a'+1, the complete ordinary binary forest at a is a subset of that at a'. This follows from the deterministic descendant closure and unique supply, not a comparison of the two five-source forests. Also c'=v5(2^a'+1)>=c, hence X'>=X. If X'=X then the difference in nonnegative five-adic contributions is exactly zero. Thus c'=c, Q=(2^a'+1)/(2^a+1) has no 5-factor, and every new ordinary descendant has t=0. The complete quotient is pure. Sections 1–2 apply.

Consequently, for any fixed-transfer class of genuine solutions, every distinct comparable pair a,a' (with odd quotient) satisfies: a even, 2^(a+1)-1 prime, and a'/a=r^k with k<=a(a+1)+1. If a is odd there is NO larger comparable exponent at the same X. Fix the first exponent M in a strictly increasing chain with constant X. All later exponents have the form M r^k by Section 2. Once the first strict step chooses r, divisibility forces all later r to be the same prime; their exponents k strictly increase. Bound (3) makes an infinite chain impossible. A strictly increasing odd-divisibility chain with merely bounded X has monotone integer X, which eventually stabilizes, and is therefore impossible too. This excludes ALL such infinite chains, even if the allowed prime factors of a are not a priori bounded and all e values and forest parameters are free.

For any infinite family with bounded X and distinct a, choose an infinite subfamily with constant X. It must contain an infinite antichain for odd divisibility. Here is an elementary proof avoiding a hidden compactness assumption. If some exponent M has infinitely many strict odd multiples in the family, their ratios are r^k with k uniformly bounded by (3). Infinitely many distinct r occur, and selecting one exponent per r gives pairwise incomparable exponents. Otherwise every exponent has finitely many comparable larger ones, and finitely many smaller ones (divisors). Greedily remove these finite sets and select an infinite antichain. This also covers varying dyadic valuations; elements with different v2(a) are already incomparable for odd divisibility. In particular, if one additionally fixes a finite set of possible odd prime factors and a finite set of possible v2(a), an infinite bounded-X family is impossible: select one v2 and an infinite sequence of exponent vectors in N^d, extract a coordinatewise nondecreasing subsequence (inductively choose a constant or increasing subsequence in each coordinate), and obtain an infinite odd-divisibility chain. Earlier finite-support caps were conditional; the main new conclusion here is the obstruction to all chains without a prime-alphabet bound.

The displayed parent exponent filters alone do not force a comparable subsequence. For example e=103 and a=2p for arbitrary odd primes p give infinitely many pairwise incomparable exponent pairs satisfying the displayed raw congruence hypotheses: e=1 mod6, e prime greater than the listed d, 8 not dividing e and none of the three large exclusions divides e; a even, v2(a)=1. This is an exponent-only illustration, not a claim that e=103 survives all later source restrictions, and not a family of solutions. It shows why the chain theorem cannot be turned into H2 by a combinatorial pigeonhole argument using those raw filters.

## 4. M — even unbounded X cannot ascend with bounded increments, without nesting e

The binary side already suffices if successive transfer increments are bounded. For two comparable binary exponents a<a', set d=X'-X>=0, D_Y=Y'-Y. Since Y=floor(X log2(5)), 2d<=D_Y<=3d. Put R=5^d/2^D_Y. Binary forest inclusion implies

    F(D2')/F(D2)=R (1+2^-a)/(1+2^-a')>=1,
    R>1-2^-a.                                                   (4)

For d>0, R!=1 by unique factorization, and |R-1|>=2^-D_Y by an integer numerator. Assume along a chain d<=D, fixed integer D>=1, allowing d=0 steps. If a>=3D then every positive step has |R-1|>=2^-3D, and (4) excludes R<1. Therefore R>=1+2^-3D, and every such positive step multiplies F(D2) by at least 1+2^-3D. Zero steps cannot decrease F(D2). Since F(D2)<2 and starts at >=1, Bernoulli's inequality gives N<2^(3D) positive steps after a>=3D. Before that threshold there are finitely many increasing positive integer exponents. Thus X stabilizes eventually in every infinite chain with bounded increments, even if X was not assumed bounded and e is not nested. Section 3 then gives a contradiction.

For a finite chain starting at fixed a_0=M>=2, with odd step multipliers bounded by Q>=3 and d<=D, an explicit uniform upper bound for every member follows. There are at most 3D+2^(3D) positive steps (use the looser integer count also before the threshold). Between them the zero-step runs are pure from their own starting exponent A, and Section 2 bounds the total exponent ratio by Q^[A(A+1)+1], because any run's first prime multiplier is <=Q. A subsequent positive step multiplies by at most Q. Thus if C=3D+2^(3D), A_0=M and

    A_{j+1}=A_j Q^[A_j(A_j+1)+2],

then a_i<=A_{C+1} for every member of every such finite chain. D=0 requires just the first pure-run bound (3). This is a genuine upper bound for the stated chain class, not a search range or a claim that all H2 exponents arise from one chain with bounded increments and multipliers.

## 5. M — two-source nesting forces an exponentially large transfer jump

Now assume both a' is an odd multiple of a and e' is an odd multiple of e. Equality is allowed on either side. The two full forests are each nested under their own source divisibility. If e'>e, the ordinary root product (5^e+1)/2 strictly grows, and squarefree unique supply forces new ordinary roots. Hence Y'>Y and X'>X. If e'=e then D5 is identical, Y'=Y and X'=X. This also shows a'=a,e'>e is impossible under (E). For d>0 put R as in (4). The monotonicity of BOTH exact source ratios gives

    (1+2^-a')/(1+2^-a) <= R <= (1+5^-e)/(1+5^-e').                (5)

In particular, with m=min(a,e),

    0<|R-1|<2^-m,    |R-1|<2^(-2X),                              (6)

using a>=2X and e>=X and 5^-X<4^-X. For the lower side use R>1-2^-a; for the upper side R-1<5^-e. This is a coupled estimate between DIFFERENT exact balances, not the earlier one-solution frontier height estimate.

Use the rational-number version of Matveev, Theorem 2.1 of Languasco, Luca, Moree and Togbe, *Sequences of integers generated by two fixed primes* (2025), DOI https://doi.org/10.1007/s12188-025-00293-9 (statement checked from the publisher's HTML, no GitHub). Apply it to gamma1=5, gamma2=2, b1=d>0, b2=-D_Y<0, B=3d. The two heights are ln5 and ln2, so the numerical coefficient is less than

    2 * 30^5 * 32 * 2 = 3110400000 < 2^32.

Converting to base-two logarithms (ln2>1/2 and ln B<=log2 B) gives

    log2|R-1| > -2^33 (1+log2(3d)).

Combine with (6):

    m < 2^33 (1+log2(3d)),
    X < 2^32 (1+log2(3d)).                                      (7)

Equivalently d>2^[m/2^33-1]/3 and d>2^[X/2^32-1]/3. The external theorem is a paper input; it has not been formalized or kernel checked here. The exact calculation verifies its safe integer coefficient bound, not the transcendence theorem itself.

For fixed integers C>=1,k>=0, if d<=C m^k, put L=ceil(log2(3C)). Then (7) yields m<2^33(1+L+k log2 m). For m>=16, log2 m<=sqrt(m) (equality at 16 and the derivative of sqrt(m)-log2 m is positive there and thereafter). It follows, including the trivial small m cases, that

    m < 2^66 (1+L+k)^2.                                         (8)

Similarly d<=C X^k implies X<2^64(1+L+k)^2. This directly rules out every unbounded-X chain satisfying both source nestings and a uniform polynomial bound on the positive transfer increments. Since Section 3 already excludes bounded-X infinite chains, no infinite such chain of solutions exists. In particular, if both odd step multipliers are bounded by C, then d<=X'<=min(a',e')<=C min(a,e)=C m. Thus (8) bounds m at every strict five-exponent increase. In an infinite chain with increasing a and nondecreasing odd-divisible e, either e stabilizes (then X stabilizes, Section 3) or e tends to infinity (then m tends to infinity, contradiction to (8) on the infinitely many strict e increases). This handles bounded multiplicative jumps in both exponents without imposing a uniform initial bound on X, e, forest size or depth. It does NOT rule out arbitrarily large transfer jumps, antichains, or independently changing nondivisible five-exponents.

## 6. Executed checks and Lean status

`bash RUN.sh` runs both standard-library Python implementations and compares byte-identical canonical JSON. `audit.py` uses Fractions and trial division, `verify.py` independently uses alternating geometric sums, integer cross-products, a sieve-driven supply graph, and iterative modular arithmetic. Regressions cover the symbolic inequalities and congruence calculations, not a finite scan asserted to imply a universal statement.

- 1,905 quotient normalizations and gap comparisons, 127 polynomial identities.
- 1,638 coprime quotient pairs.
- 1,980 ordinary periodic prime-power obstructions; 9 exceptional prime and 36 exceptional composite cases. These verify the elementary modular calculation, not that every quotient's forest exists.
- 4,128 relaxed normalized-transfer controls (41 positive, 56 negative and 32 zero compatible differences in the tested pairs). They are arithmetic tests, not unitary-perfect examples.
- 47,840 bounded-increment one-sided gap checks.
- Three genuine balances outside H2: (a,e)=(2,1),(6,1),(18,4). The first two form a fixed-transfer extension from 2 to 6, and the pure quotient is 13 with full forest {7,13}; this confirms that a single pure extension can exist and that a proof excluding every pure extension for all positive e would be false. The third example has different X and its e is not an odd multiple of the first two, so is NOT used as a joint-nesting example.

All checks passed; output `ALL_NESTED_DIVISIBILITY_REGRESSIONS_REPRODUCED`. The two implementations' complete outputs match. Prior ZIP-manifest checks are listed separately and not counted as new proofs. `NestedDivisibilityArithmetic.lean` contains five candidate arithmetic/disjointness lemmas and five `#print axioms` queries; there is no declaration purporting to prove H2. `lean`, `lake`, and `elan` are absent; no pinned FormalConjectures workspace/checker is mounted. Thus no compilation, official checker or new axiom audit has been performed, and the new kernel-accepted declaration count is ZERO. Forest lemmas and Matveev usage remain paper-level. `UCRT64.md` gives a non-destructive offline procedure to test the auxiliary file with the user's existing pinned environment. The historical target path is known; a one-file official solution cannot honestly be created until the missing proof and its integration are complete. No unofficial axiom or unfinished proof term was added to the candidate.

## 7. O — precise remaining problem

Bounded X: the full class of divergent odd-divisibility chains is eliminated. The remaining possible families can be infinite antichains (e.g. a=2 times varying large primes at the exponent-only level, or unbounded v2(a)). Actual prime-source forests of such incomparable exponents need not be nested. There is no argument that combines them into a genuine common multiple balance; in fact even local pure descendant closures may collide (13 and 41 both supply 7), so union of admissible-looking packets is not automatically admissible. No universal fixed-X a cap proved here.

Unbounded X: all one-sided nested chains with bounded increments, and all joint nested chains with polynomial increments (in X or in min(a,e)), are excluded. Arbitrarily fast jumps and nonnested families are not eliminated. No argument that all actual solutions belong to one of the ruled-out classes. The earlier pure-packet forbidden interval also cannot be assumed for arbitrary charge. We stop the attempt to force comparability using raw exponent congruences, since the explicit antichain above defeats it. Next priority is an exact two-source argument comparing or excluding incomparable binary source exponents, particularly a=2q with q unbounded and fixed X, and controlling the genuinely nonnested unbounded-X family. Do not expand a finite congruence sieve or multiplier alphabet merely to increase the number of eliminated small cases.

Sources: prior fixed target https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/target_H2.txt (not fetched); parent PR https://github.com/lefttosolve2/open-math-agents/pull/42923 (not fetched); saved log with displayed type; Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf (inherited path-comparison method, not a finiteness result for H2); Matveev in Languasco et al., Theorem 2.1, https://doi.org/10.1007/s12188-025-00293-9. No GitHub operation or official assignment/schedule change performed. All new files are local/unpublished.
