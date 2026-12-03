# Erdős 1052 — explicit five-exponent recurrence and sublinear odd-factor count

2026-12-03 JST. M = mathematical proof, C = executed arithmetic controls, P = uncompiled Lean candidate, O = open. **Original H2 absolute bound is NOT established.** No GitHub API, fetch, push, PR or ledger mutation. The immediately preceding `erdos1052_forced_parent_20261203` RUN.sh was replayed successfully (`ALL_FORCED_PARENT_CONTROLS_REPRODUCED`); its high-dyadic count theorem and earlier low-dyadic forced-leaf lemmas are inputs, not new counts. Stored original target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`; exact-definition blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. Earlier reports include exponential-type estimates in Y and a; the present recurrence gives a direct explicit function of X with a varying additive term. No literature-wide or concurrent priority claim, or claim that X<=15 had not already been excluded.

## 1. Exact setting

Positive a,e, a finite set P of distinct primes excluding 2,5, and

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p.       (E)

The ordinary prime supply is unique and edges p -> q|p+1 decrease. Thus the ordinary binary and five-source descendant forests D2,D5 are complete and disjoint. Set

    X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1),
    U=prod_D2(1+1/p), V=prod_D5(1+1/p), Z=5^X/2^Y,
    R=2^(Y+1)/5^X.

Exact cancellation gives U(1+2^-a)=Z and V(1+5^-e)=R, with ZR=2. Hence 1<Z,R<2, X,Y positive, Y=floor(log2(5^X)), X<=e, Y<=a, |D5|<=Y, and e=X+sum_D5 v5(p+1). Every ordinary vertex in D5 is <=5^e+1 because each root divides that source and descendants decrease.

## 2. M1: explicit effective five-exponent bound (no bound on any prime)

List D5 as p_1<...<p_N, N<=Y. Write F_j=prod_{i<=j}(1+1/p_i), H_j=sum_{i<=j}v2(p_i+1), T_j=sum_{i<=j}v5(p_i+1), s_j=X+T_j. All prefixes are downward-closed, so cancellation within the prefix gives F_j=2^H_j 5^T_j/D_j where D_j is the product of its ordinary roots, not the product of all vertices. In particular F_j<R because F_j<=V=R/(1+5^-e)<R. Its nonzero positive rational gap obeys

    R-F_j = [2^(Y+1-H_j) D_j - 5^(X+T_j)] 2^H_j/(5^X D_j)
          >= F_j / 5^s_j.                                   (1)

Here the bracket is a positive integer, and H_j<=Y ensures its exponent is nonnegative. The empty prefix works as well.

For j<N, put p=p_(j+1). Using prod(1-z_i)>=1-sum(z_i) for 0<=z_i<=1,

    R-F_j = R/(5^e+1) + V(1-prod_{i>j}p_i/(p_i+1))
          < R (N-j+1)/p.                                    (2)

The source bound p<=5^e+1 is essential for including the first term. Combining (1),(2),

    p < R (N-j+1) 5^s_j/F_j <= 2^(Y+1)(N-j+1)5^T_j.

The rightmost number is an even integer. Since p is odd,

    5^v5(p+1) <= (p+1)/2 <= 2^Y (N-j+1)5^T_j.

Thus, with c(k)=floor(log_5((R/2)*k)),

    s_(j+1) <= 2s_j+c(N-j+1).                                (3)

For k>=2, c(k)>=0. It is increasing (nondecreasing) in k. Define E_0=X and for 0<=j<Y set

    E_(j+1)=2E_j+c(Y-j+1).

Induction gives s_j<=E_j for j<=N; E_j is nondecreasing, and s_N=e. Therefore **e<=E_Y=E(X)**. All floors are computable by exact integer comparisons; no logarithm approximation is used in the audit. Also c(Y-j+1)<=floor(log_5(3X)), because Y<3X. Consequently

    e <= 2^Y [X+floor(log_5(3X))]
      < 5^X [X+floor(log_5(3X))].                            (4)

For fixed X this bounds e even if a and every binary-forest parameter are unbounded. Since X<=floor(a/2) and Y<=a, the same proof gives

    e <= 2^a [floor(a/2)+floor(log_5(3 floor(a/2)))],          (5)

when a>=2; if a=1 then X>=1,Y>=2,Y<=1 impossible in the present E setting. Compare any sharper old bound when available. Neither (4) nor (5) yields an absolute bound on a or X. Examples E(1)=4, E(2)=32, E(3)=192, E(4)=2528, E(5)=12224, E(10)=92274672.

## 3. M2: uniform gap for positive-charge prime-power packets

Write a=2^t u with u odd. For each q^m||u, q odd prime, the cyclotomic factors at q^{j+1}, 0<=j<m, are

    C=Q(d,q)=(2^(dq)+1)/(2^d+1), d=2^t q^j.

Their ordinary descendant forests are pairwise disjoint across all q,j. The total packet charges are at most X. If T=v5(C)+sum_{packet}v5(p+1)>0 and H=sum_{packet}v2(p+1), its abundance is

    F=2^H5^T/C=2^(H-d(q-1))5^T (1+x)/(1+x^q), x=2^-d.

Every such packet has an ordinary prime: C>1 and is not a power of 5. Indeed if d is odd or divisible by 4, 5 does not divide the source, so not C. If d=2 mod4, v5(C)=v5(q) by elementary LTE, hence at most 1. For d>=2, q>=3, C>=13>5. (Alternatively use the prior bound v5(2^a+1)<=2 and check the only small even-d Q=13.) Thus 1<F<2. Put k=d(q-1)-H. Since F>5^T 2^-k, F<2 forces k>=1, and F>1 forces y=5^T/2^k>1/(1+x)>1/2. In particular 2^k<2*5^T.

**Gap theorem:** for every such packet, regardless of d,q,

    F-1 > 1/(32*25^T).                                     (6)

Proof in three cases:

* If 2^d>=4*5^T, then x<=1/(4*5^T). The rational y is not 1 by prime factorization. If y<1, then y<=1-1/2^k<1-1/(2*5^T) and F<=y(1+x)<1, contradiction. Hence y>1 and F-1>1/(2*5^T).
* Otherwise 2^d<4*5^T. Let A=y(1+x)=5^T(2^d+1)/2^(k+d), so A=F(1+x^q)>1 and A-1>=2^(-k-d)>1/(8*25^T). If 2^(dq)>=16*25^T then x^q<=1/(16*25^T). Therefore F-1=(A-1-x^q)/(1+x^q)>1/(32*25^T).
* In the remaining case 2^(dq)<16*25^T. The positive rational F-1 has denominator dividing C<2^(dq), so F-1>=1/C>1/(16*25^T).

This proves (6) for arbitrary exponent magnitudes, and does not require a bound on number of vertices or leaves.

## 4. M3: sublinear multiplicity bound in transfer

Let B be the number of positive-charge prime-power packets, with positive integer charges T_1,...,T_B and sum <=X. They are disjoint and the product of all ordinary abundances is <2. Thus 1+sum_i(F_i-1)<=prod_i F_i<2, and by (6)

    sum_i 25^(-T_i)<32.                                     (7)

For any integer M>=1, at most 32*25^M-1 packets have charge <=M, and at most floor(X/(M+1)) packets have charge >=M+1. Hence

    B <= B0(X):=min(X, min_{M>=1}(32*25^M-1+floor(X/(M+1)))). (8)

This minimum is effective: terms eventually exceed X, and once 32*25^M-1>=X no later term can improve X. A second bound by AM-GM (B>0) is B*25^(-X/B)<32, equivalently B^B<32^B*25^X. No rounding or approximation is needed to check this integer condition.

Prior forced-parent theorem (replayed) gives Omega(u)<=2B when t>=3; in original H2 the remaining t are 0,1 (t=2 is excluded). For t=0, every j>=1 packet is charged since d odd>=3, whereas all pure j=0 packets require the same leaf 7 (the base already supplies 3), so at most one is pure: Omega(u)<=B+1. For t=1, q!=3 has all positive even j charged by d+1 composite; for q=3 all j>=1 are charged (one-leaf argument: H=2d, so chain from 2^(d+1)-1 forced to double at every step; d=6 forces 253 composite, d>=18 and 5 not dividing d forces a composite multiple of 11 because ord_11(2)=10). Pure j=0 at d=2 requires leaf 7, at most one. Each q with charged first packet has m<=2B_q; at most one exceptional q with pure first packet has m<=2B_q+2. Thus **Omega(u)<=2B+2 for every original H2 solution**. No unproved low-parity prime-count theorem is used beyond the prior forced-leaf and chain arguments stated here.

For high t, T_1(base)>=2 (prior result), so X in (7),(8) can be replaced by X-2. Combine with the prior count Omega(u)<=2K, K=floor((X-2)/4) when e=2 mod4, and K=floor((X+1)/4) when e=4 mod8. Thus high t:

    Omega(u) <= min(2K,2 B0(X-2)).                           (9)

For the full original H2 use Omega(u)<=2B0(X)+2 (and min with earlier 2X). Taking M=floor(log(X)/(2 log 25)) when X>=625 gives B<=32 sqrt(X)+2 log(25) X/log(X), so Omega(u)=O(X/log X) uniformly. This is asymptotically stronger than O(X), although its constants are conservative and the earlier bound often wins at small X. This does not bound X itself.

## 5. C: finite exact relaxed enumeration for X<=15, all a

This is a cross-check and a general fixed-X decision procedure for the *five-source forest*, not a claim of new lower-bound priority or of a complete H2 search. It requires only E, e>=41 and 8 not dividing e. Split e odd, e=2 mod4, e=4 mod8. Forced vertices (and locked source roots) respectively: {3} (3); {7,13} (13); {79,157,313} (313). These follow from 3|5^e+1 for odd e, 13|5^e+1 in the second class, 313|5^e+1 in the third class, and the exact successors 13+1=2*7,313+1=2*157,157+1=2*79,79+1=2^4*5. Source roots cannot be consumed by another vertex. At most one ordinary prime is 2 mod3 by unique supply; in the odd-e class there are none because 3 is already supplied by a source. We do not assume a even, particular t, or extra H2 congruences.

For fixed X, compute Y and R as above. Recursively build a prefix with its used 2,5 charges H,T, abundance F, current roots, sorted labels, and remaining forced vertices. A future actual vertex must have

    p+1=2^h 5^s product(children),

where 1<=h<=Y-H, s>=0, children form a subset of unused roots excluding the locked root. Each child is consumed at most once. The next p is strictly greater than the last label and at most the first missing forced vertex, if any. By (2), with left=Y-H,

    p < R(left+1)/(R-F).

Since e>=41 we also have R-V<=R/(5^41+1), hence whenever R-F>R/(5^41+1),

    p <= R*left/(R-F-R/(5^41+1)).

These are exact rational upper bounds depending on the actual prefix, not an assumed magnitude cutoff. Consequently each enumeration of h,s,children is finite, and recursion depth <=Y. We discard F>=R, unavailable required 2-charge, or labels with a proper divisor among primes <=97. No claim is made that surviving labels are primes: this permissive relaxation cannot remove actual solutions, and only makes negative results stronger. In particular no probable-prime assumption is used for large labels. At H=Y require all forced labels, e=X+T>=41 with the class residue, and exact source identity 2*product(roots)=5^e+1. By induction every actual D5 occurs in this enumeration. A hit would still require further checking; absence of hits is a rigorous exclusion, provided the exhaustive code is correctly executed.

Primary `five_forest_search.py` uses Fraction and combinations, incremental abundances, trial-generated small prime list. Independent `verify_forest.py` uses integer root-product cancellation, integer cross-multiplied bounds, bitmask subsets, reversed h/s loop, independent sieve and gcd wheel. Every one of 45 X/class cases agrees, including counts at each consumed-2-charge level and terminal counts. 468549 visited states, 89614 complete-budget terminal tests with all forced labels, zero relaxed hits. Thus X>=16 for E with e>=41 and 8 not dividing e; this is a lower bound ONLY and may overlap stronger earlier work. Search beyond X=15 was attempted but the command timed out; no claim about any unfinished case. The logs contain only the 45 completed cases. The complete search proof and code also permit extending fixed-X testing but such extension is not a proof of an absolute X upper bound.

## 6. Combined upper bounds and open obligations

Let Q be the largest prime factor of u, with Q=1 for u=1. For the original H2, given independent finite X<=K, t<=T, Q<=L (L>=1), set Y_K=bit_length(5^K)-1, M_K=2B0(K)+2. The functions in (8) are nondecreasing in K (a pointwise minimum of nondecreasing functions). Then

    a <= A=2^T L^M_K,
    e <= E*=5^K (K+floor(log_5(3K))),
    |P|<=a<=A,
    p<=max(2^A+1,5^E*+1)=P*,
    n<=2^A 5^E* (P*)^A.

These are finite, explicit conditional upper bounds on ALL quantities. The three independent caps on X,t,Q are **not** proved. Bounding X already bounds e, and conversely e bounds X. Bounded X and bounded odd-factor multiplicity do not control Q or t. In particular u=q (m=1) with q large, or u=1 with t large, are not excluded by a factor-count inequality. No absolute a bound, no H2 closure, no complete Erdős 1052 proof is claimed. The original problem remains open on https://www.erdosproblems.com/1052. Related classical source: S. W. Graham, *Unitary perfect numbers with squarefree odd part*, Fibonacci Quarterly 27 (1989), 317–322, https://www.fq.math.ca/Scanned/27-5/graham.pdf (p.319 inspected; only the chain envelope is relevant here, not a classification of repeated-five cases).

`audit_bounds.py` tests 23186 admissible packet arithmetic ratios (814 inadmissible synthetic parameter choices skipped), 100 recurrence rows, and three exact known repeated-five-or-single-five balances (a,e)=(2,1),(6,1),(18,4). These synthetic ratios are not claimed actual solutions. The universal proofs are the arguments above, not finite extrapolation. `ExplicitBoundsArithmetic.lean` contains elementary arithmetic candidates only; Lean/lake absent, no kernel acceptance or axiom audit. RUN.sh verifies hashes, repeats the finite search and independent verifier, and compares logs. No official submission or remote ledger update.
