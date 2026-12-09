# Erdős 1052 — fixed dyadic packet mass and bounded radical rank force a finite five-source packet index

2026-12-09 JST. Status **M** all-size paper theorem; **C** small exact arithmetic and finite-gap checks; **O** full H2 and Erdős #1052 still OPEN. This is a *local* five-source packet theorem, not an absolute bound on `a`, `e`, `X` or leaf count. No Lean kernel or official checker pass is claimed.

## 1. Exact target, hypotheses, and relevant prior proofs

The literal Left to Solve H2 target is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`, stored unchanged in `../h2-further-proof-20261207/TARGET_H2.txt`. It asks for a uniform absolute bound on `a=padicValNat 2 n` under its entire actual predicate, including `e>=41`, all 5-adic exclusions, both even/odd e permitted by the formal statement, and all 2-adic exclusions. We derive necessary results from the broader exact balance

    (2^a+1)(5^e+1) product_{p in P}(p+1)
        = 2^(a+1) 5^e product_{p in P} p                 (E)

for positive a,e and a finite set P of distinct primes other than 2,5. Every ordinary prime has exactly one source/parent supplier, so the complete ordinary plus-closed source forests are disjoint. A row has `p+1=2^h 5^w prod(children)`, `h>=1`. For every complete forest C, define `H(C)=sum v2(p+1)`, `W(C)=sum v5(p+1)`, `F(C)=prod(1+1/p)`. All packet subproducts F(C) lie in [1,2), and |C|<=H(C).

Write `e=bv`, `b=2^s>=2`, v odd. For each d|v,d>1, the five-source packet is

    Q_d=Phi_(2d)(5^b)>1,
    D_d=b phi(d),  f_d=Q_d/5^D_d.

Its own genuine complete source forest C_d satisfies the exact packet telescope

    Q_d F(C_d)=2^H_d 5^W_d.                            (1)

All ordinary prime roots of distinct packets (including the base `(5^b+1)/2`) and all their descendants are disjoint. No X bound, other-packet mass bound or binary-source restriction is imposed in this theorem.

Relevant prior work: `../five-packet-height-20261209/PROOF.md` and `HEIGHT_GAP.md` give the high-dyadic H>=7 and height-gap special cases. `../primitive-radical-gap-20261204/PROOF.md` uses the same cyclotomic moving-core normalization with a bound on *five charge*, retaining possible infinite prime rays. Our new local condition is instead a bound on the packet's *total dyadic mass*, which bounds every vertex count and eliminates those ray limits outright. Prior fixed-X bounds constrain the **whole** five forest; this theorem assumes no total X cap.

## 2. Main theorem and corollaries

**Theorem T.** For every fixed pair H0>=1,K>=1, there exists a finite, effectively computable integer B(H0,K) such that, in any actual E, for ANY even five exponent `e=2^s v` (s>=1,v odd) and ANY d|v,d>1,

    H(C_d)<=H0 and omega(d)<=K  ==>  2^s<=B(H0,K), d<=B(H0,K).

The `2^s` bound does not require an omega(d) cap. More precisely:

(a) With H(C_d)<=H0 alone, the dyadic base b=2^s is bounded in terms of H0.

(b) For every fixed b,H0,K, the index d is bounded in terms of b,H0,K. This remains true if the source forests belonging to all *other* packet indices have arbitrarily many vertices and unbounded cross-charge W.

**H2 consequence.** In the high-dyadic branch (`4|a`), e must be even and s=1 or 2 under the original H2 filters. If e=2^s v and omega(v)<=K with v->infinity, then necessarily

    H(C_v)->infinity,
    Y=H(five forest)->infinity,
    X=v5(2^a+1)+W(binary forest)->infinity.

The first assertion is local to the top packet and independent of the other packets. It does NOT show that X cannot grow or that `a` is bounded. In particular, if a packet d=q^t is a single odd prime-power index, fixed H(C_d) gives a computable bound on q^t without bounding other packet charges.

## 3. Exact Mobius normalization and finite integer signatures

Put `m=d/rad(d)` and `R=rad(d)`. The exact Mobius product gives

    f_d = prod_{z|R} (1+5^(-b m z))^mu(R/z).            (2)

Indeed only t=mz contribute in `prod_{t|d}(5^(bt)+1)^mu(d/t)`, and `phi(d)=m phi(R)`. Bounding `log(1+x)<=x` and summing over ALL integers, not merely divisors, yields

    |log f_d| <= 5^(-b m)/(1-5^(-b)).                  (3)

In particular f_d->1 whenever bm->infinity, uniformly in the number of prime factors of d. For any b>=2 one also has inherited exact bounds

    23/24 < f_d < 24/23.                                (4)

From (1), for nonempty C_d, F(C_d) in (1,2), hence with h=H(C_d), j=W(C_d)-D_d,

    23/24 < 2^h 5^j < 48/23.                           (5)

For a fixed H0 the integers 1<=h<=H0 and j in Z satisfying (5) form a finite *effectively enumerable* list, irrespective of d,b,e,X,side branches.

## 4. A compactness lemma for bounded vertex sets

**Lemma.** Let S_n be sets of distinct ordinary primes outside {2,5}, with |S_n|<=H0. Along a subsequence, their products F(S_n)=prod(1+1/p) converge to F(S_*) for a FINITE ordinary-prime set S_* with |S_*|<=H0. If a fixed positive integer M has none of its odd prime divisors in S_n, then also gcd(prod_{p in S_*}p, M)=1.

Proof. Sort every S_n, pad unused places with infinity, and sequentially select subsequences so each of the at most H0 coordinates stabilizes at a particular prime or tends to infinity. Factors for divergent primes tend to 1. For the forbidden set, a fixed prime dividing M never occurs in any S_n, so cannot be a stable limit. QED.

**Largest-prime denominator principle.** For any nonempty finite ordinary-prime set S, the largest p in S remains a prime factor of the reduced denominator of F(S). Indeed no numerator q+1, q in S, is divisible by p: for q<p, q+1<p because q and p are distinct odd primes, and p does not divide p+1. Thus F(S) is never 1 and never a rational with denominator supported only on {2,5}. Furthermore, if the reduced denominator of T contains ordinary primes *only* dividing M, then T!=F(S) whenever S avoids all prime factors of M. These are all-size elementary statements, with no primality sampling.

## 5. Proof of the uniform base bound (part a)

Suppose b_j=2^s_j->infinity while H(C_d)<=H0. Pass to a subsequence with constant h=H(C_d) and j=W_d-D_d by (5). Equation (3) gives f_d->1. Equation (1) yields

    F(C_d)=2^h 5^j/f_d -> T=2^h 5^j.

Lemma 4 supplies a finite set S_* with F(S_*)=T. If S_* is nonempty, its largest prime appears in the reduced denominator, whereas T has denominator supported on {5}. If S_* is empty, 1=T, contradicting h>=1 and the multiplicative independence of 2 and5. Hence no such unbounded b_j exists.

## 6. Proof of fixed-b, fixed-radical-rank index finiteness (part b)

Fix b,H0,K and suppose actual E packets with d_n->infinity, omega(d_n)<=K and H(C_d_n)<=H0. Thin to fixed h,j using (5). Put m_n=d_n/rad(d_n).

**Case I: m_n->infinity on a subsequence.** By (3), f_d_n->1. The same proof as Section 5 yields a forbidden finite prime product F(S_*)=2^h5^j.

**Case II: m_n is bounded on a subsequence.** Thin further to m_n=m fixed. Write R_n=rad(d_n) and factor its at most K distinct primes in increasing order; pad absent positions. Choose a subsequence in which each coordinate is eventually one fixed prime or tends to infinity. Let R0 be the product of the FIXED radical primes (including all primes dividing m). Let R1,n=R_n/R0; since d_n=m R_n diverges, R1,n is nontrivial, all its prime divisors tend to infinity, and their number stabilizes at t>=1. Put epsilon=(-1)^t and c=m R0. Then c is a FIXED proper divisor of d_n for every late n.

Split the exact product (2) into factors indexed by z|R0 and those z divisible by an R1,n prime. Every latter z >= min(R1,n prime)->infinity, and their total logarithmic absolute contribution is bounded by the tail of the geometric series. Consequently

    f_d_n -> f_c^epsilon,
    f_c=Phi_(2c)(5^b)/5^(b phi(c)).                  (6)

Here Phi_(2c)(5^b) for c=1 means 5^b+1 (not its half source factor); its ODD prime roots still belong to the base source. The identity f_c corresponds to the fixed-core Möbius product with `c=m R0`.

By (1), (6), and Lemma 4 the finite stable support S_* must satisfy

    F(S_*) = 2^h 5^j / f_c^epsilon.                  (7)

Set Q_c=Phi_(2c)(5^b), D_c=b phi(c); for c=1 set Q_1=5^b+1 and D_1=b. Because c|d_n|v_n with d_n/c odd, every odd prime divisor of Q_c is a true five-source prime of the SAME actual E_n, belonging to a separate lower packet c (or its base source). The packet forests are disjoint. Therefore none of these primes belongs to S_*.

If epsilon=-1, (7) becomes

    F(S_*) = 2^h 5^(j-D_c) Q_c,

whose reduced denominator has only prime 5, so S_* cannot be nonempty. S_* cannot be empty either: Q_c has an ordinary prime divisor, so the right hand side is not 1.

If epsilon=+1, (7) is

    F(S_*) = 2^h 5^(j+D_c) / Q_c.

The odd ordinary part of its reduced denominator contains the ordinary prime divisors of Q_c (no such prime can cancel against powers of 2 and5). If S_* is nonempty, its largest prime MUST be one of those excluded lower-packet source roots, contradiction. If empty, the right side cannot be 1, again because Q_c has an ordinary factor.

Thus Case II also contradicts bounded h. No divergent index sequence exists, proving part (b). Combining part(a) with the FINITELY MANY powers b below its bound gives the common finite bound B(H0,K). QED.

**Why Q_c contains an ordinary prime:** If c>1, Phi_(2c)(5^b)>1 is an odd integer coprime to5. If c=1, 5^b+1 has exact 2-adic valuation one for even b>=2 and is greater than 2, so (5^b+1)/2 is a nontrivial odd integer coprime to5. All its odd prime factors are ordinary source roots of E.

## 7. Effectivity: a terminating rational-gap computation

The preceding compactness proof proves existence of finite bounds. It can be made effective without unproved factorization, analytic prime distributions or searching for actual E witnesses. For rational T>0, T!=1, integer h>=0, B>=2 and positive integer M with no allowed representation T=F(S) by <=h distinct ordinary primes p>B satisfying gcd(p,M)=1, define a positive rational lower bound Delta(h,B,T;M) as follows. It bounds |T-F(S)| for all such S.

- If h=0, Delta=|T-1|. If T<1, Delta=1-T (all F(S)>=1).
- If T>1 and h>=1, choose integer P>=max(B,2h,ceil(4h/(T-1))). If every p in S exceeds P, then F(S)<=(1+1/P)^h<=1+2h/P<=1+(T-1)/2, giving |T-F(S)|>=(T-1)/2.
- Otherwise take the SMALLEST p in S with B<p<=P and p ordinary prime coprime to M. Factor out (p+1)/p, recurse to h-1, cutoff p and target T'=Tp/(p+1), keeping forbidden M. Set Delta to the minimum of |T-1|, (T-1)/2, and all positive scaled recursive bounds `(p+1)/p*Delta(h-1,p,T';M)`.

Each recursion lowers h. All targets encountered are nonrepresentable (otherwise the original target would equal a finite product), hence no recursive target equals 1 and every exact lower bound is positive. Primality of candidate p is decidable by exact integer algorithms and the integer list p<=P is finite. Thus Delta is effectively computable, albeit potentially enormous.

There is also an exact uniform moving-core error bound. If d=mR0R1 with R0,R1 squarefree and coprime, and each prime of R1 is at least P, put c=mR0, epsilon=(-1)^omega(R1), and

    eta=5^(-b m P)/(1-5^(-b)).                        (8)

The Möbius factors corresponding to divisors that contain a prime of R1 contribute a ratio `f_d/f_c^epsilon` in `[1-eta,1/(1-eta)]` whenever eta<1. Therefore the packet abundance differs from its core target T_c=2^h5^j/f_c^epsilon by at most

    |F(C_d)-T_c| <= T_c * eta/(1-eta).                (9)

For the case with m large, use P=1 and core normalized factor 1, so eta=5^(-bm)/(1-5^(-b)). For the case b large use eta=5^(-b)/(1-5^(-b)).

Choose thresholds large enough that (9) falls STRICTLY below the corresponding positive Delta for the finite target list (5). Such thresholds bound b and m. Then, for fixed bounded b,m, bound the remaining at most K radical primes inductively in increasing order. At each stage the already chosen primes and rad(m) give a fixed core c, there are only finitely many core possibilities, and the error estimate (8) bounds the next prime using the same Delta with forbidden ordinary factors of Q_c. This is a finite nested recursive algorithm, which computes some B(H0,K) without an a-priori index cutoff. It is not designed for practical factorization of astronomically large packets.

## 8. Consequence for the previous seven-height gap and all-minimal family

For literal high-dyadic H2 one has b=2 or4. Fix any K. If the top nonbase packet C_v has dyadic height 7, then theorem T with H0=7 implies `v<=B(7,K)` whenever omega(v)<=K, *even when all other packet charges are unrestricted*.

Independently, if EVERY nonbase five-source packet has height 7, previous `HEIGHT_GAP.md` proves for e=2v the packet count k=tau(v)-1<=18 and X=2+3k<=56; for e=4v, k<=28 and X=3+3k<=87. Inherit the previously proved full-source bound

    e <= 5^X (X + floor(log_5(3X)))   (X>=1)

recorded in the shared ledger's `arbitrary-block-cancellation-20261206` source bridge. Thus the entire all-minimal family has explicit, if enormous, effective bounds

    e=2v all nonbase H7  ==> e <= 59*5^56,
    e=4v all nonbase H7  ==> e <= 90*5^87.          (10)

In the single nonbase (odd-prime v=q) minimal-height case the same prior bound gives e<=18750 (e=2q, X=5), or e<=109375 (e=4q,X=6), respectively. These are **bounds on e, not on a**; the original fixed-e finiteness of H2 remains OPEN. No bound on omega(v) is asserted without an explicit K assumption, and the case of unbounded radical rank is deliberately left open.

## 9. Verification, source overlap and open gap

`check.py` uses only Python standard-library Fraction, trial primality in small controls and Möbius identities. It checks exact normalized f values for prime, prime-power, two- and three-prime fixed cores, the uniform geometric tail bound (8), the termination and validity of small-h rational-gap recursions, and the inherited explicit all-minimal e constants. It does not enumerate or find H2 solutions, does not execute the huge B(7,K) recursion, and finite tests are NOT the proof. `verification.json` contains exact run counts and hashes. No new Lean source is activated and no official checker is claimed.

Previous internal sources: [prior packet-height gap](../five-packet-height-20261209/HEIGHT_GAP.md); [moving core argument](../primitive-radical-gap-20261204/PROOF.md); [unrestricted source balance](../charged-denominator-fibers-20261207/PROOF.md); [prior full-source fixed-X bound](../arbitrary-block-cancellation-20261206/PROOF.md); [literal H2 statement](../h2-further-proof-20261207/TARGET_H2.txt). Primary classical context: Subbarao–Warren (1966), https://doi.org/10.4153/CMB-1966-018-4, and Graham (1989), https://www.fq.math.ca/Scanned/27-5/graham.pdf. Problem continues open https://www.erdosproblems.com/1052. This report makes no claim of priority relative to all mathematical literature or complete reproof of the archive.
