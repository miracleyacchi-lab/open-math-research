# Erdős 1052 — packet charge-orbit bounds and unrestricted-height pure smooth exclusion

2026-12-02 JST. M = mathematical proof, C = exact certificate, O = open. Original H2 and official assignment unchanged. Starting index blob 9f2b67a992aa5ffe9f874c499fa78db58c0702fc, shared ledger blob 712acf203d3d0911fb9752bed7880e770dab355e, prior pure-tree report blob 4a05d7f056d4377c27312e4773d3aafd8aa6357b, pinned parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. Prior transfer20_b4 report blob 8a6ab07962bd54ca4340be89243689b1001f3759 establishes X>=21 and R2=2 parity, not recounted. No h-cutoff expansion is used here.

## 1. Exact packet identities (M)

Use original positive exact balance (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod p, with ordinary primes p excluding 2,5, all distinct. By ordinary-prime valuations each ordinary prime is supplied exactly once, at a source or by a successor; every ordinary child is strictly smaller than its parent. Thus complete descendant forests of disjoint source factors have disjoint vertices. Write e=b*u, b=2^v2(e) in {1,2,4}, u odd. The base 5^b+1 gives fixed complete components respectively 3; 13->7; 313->157->79. Their abundancy products F0 are 4/3,16/13,320/313. For every odd prime q and 1<=j<=v_q(u), let

    Q_j=(5^(b*q^j)+1)/(5^(b*q^(j-1))+1),
    d_j=b*(q-1)*q^(j-1), alpha=log_2(5),
    x_j=log_2(1+5^(-b*q^(j-1))).

The Q_j are odd integers >1, 5-free. Their ordinary root factors are squarefree and their complete forests pairwise disjoint and disjoint from the base by the exact balance. The prime-power packets for different q are disjoint as well (each is a distinct cyclotomic factor of 5^e+1). Write H_j=sum v2(p+1), T_j=sum v5(p+1) over packet j. Ordinary factors telescope exactly:

    F_j=2^H_j*5^T_j/Q_j,
    log_2 Q_j=d_j*alpha-x_j+x_(j+1),
    delta_j=log_2 F_j=H_j+alpha*T_j-d_j*alpha+x_j-x_(j+1)>0.

F(P)<2 by the original balance, so sum_j delta_j < log_2(2/F0), with no h, height, root or leaf bound.

## 2. Uniform multiplicity bounds with at most M nonpure packets (M/C)

If T_j=0, F_j in (1,2) forces H_j=ceil(log_2 Q_j). Define gamma_j=ceil(log_2 Q_j)-log_2 Q_j in (0,1), whether or not the packet is pure. For fixed b,q the series sum gamma_j diverges. Otherwise gamma_j->0, and ceil(log_2 Q_j)-d_j*alpha=gamma_j-x_j+x_(j+1)->0. Consequently the integer difference ceil(log_2 Q_(j+1))-q*ceil(log_2 Q_j) tends to zero and is eventually identically zero. Then ceil(log_2 Q_j)/d_j is eventually one constant rational, whose limit must equal alpha. This is impossible because 2 and 5 have distinct prime supports.

Suppose at most M of the q-power packets are nonpure, with no bound on their charges. Among the first N packets at least N-M are pure. The sum of the smallest N-M certified lower bounds on gamma_j therefore cannot reach log_2(2/F0). Divergence and gamma_j<1 show that there is an effective finite cutoff N(b,q,M). This is a bound on v_q(u), even if all other prime factors of u vary. Exact dyadic interval certificates are supplied for q<=97, b=1,2,4, M=0,1,2,4. No assumption of density of these orbits is used.

## 3. Uniform multiplicity bounds with finitely many distinct charges (M/C)

This removes the requirement that only finitely many packets are mixed. Fix any positive integer m, and suppose that the charges T_j of the q-power packets take at most m distinct values. Their magnitudes and frequencies can be arbitrary. On R/Z with circular distance, put theta_j=d_j*alpha mod 1. The packet identity yields

    dist(theta_j, alpha*T_j mod 1)<=delta_j+x_j-x_(j+1).

Summing over all q-power packets gives a strict cost budget <1: indeed (2/F0)*(1+5^-b) equals respectively 9/5,169/100,97969/50000, all <2.

For any irrational theta_1 and integer q>=2, the orbit theta_(j+1)=q*theta_j mod1 has infinitely many accumulation points. Proof: if the accumulation set L is finite, the expanding map sends L onto L (take subsequences of predecessors); it is then a permutation. All sufficiently late orbit points are within any sufficiently small epsilon of L. Choose epsilon with q*epsilon<1/2 and (q+1)*epsilon smaller than the minimum separation of distinct L points, using any small epsilon in the singleton case. The unique nearest L point at the next step must be the image of the current nearest L point, and the distance increases by the exact factor q. Since it remains <=epsilon forever, it must have been zero. But any point in a finite periodic orbit is rational, whereas every theta_j here is irrational.

Select m+1 distinct accumulation points and a positive rational separation below their pairwise distances. There are arbitrarily many disjoint finite groups of m+1 orbit indices with this separation (use subsequences converging to the chosen points). Any assignment of the group to at most m centers puts two points at the same center, so the sum of their distances to that center is at least the separation. Enough disjoint groups violate the total cost budget <1. Thus v_q(u) has an effective bound for every fixed b,q,m, independent of all actual charge values and h. A computable algorithm enumerates finite group certificates and strictly separated rational intervals until a certificate is found; the accumulation-point proof ensures termination for each fixed parameter triple. The numerical checker does not presume the orbit is dense.

C: all 72 (b,q) pairs b=1,2,4, odd prime q<=97; 576 bounds (M=0,1,2,4; m=1,2,3,4); all closed. The independent verifier checks 2016 disjoint separated groups, 7776 consecutive circular gaps, 155 exact integer packet ceilings. Generator computes log(5/4)/log(2), verifier independently uses log(5)/log(2); both use integer-certified atanh series and rational tail estimates. No floats in decisions. See summary.json for maximum exponents and product cap digit counts. If P+(u)<=97 and for every q the charges take at most four distinct values, e<10^2031. If all nonbase packets pure, e<10^60 under the same prime-support hypothesis, all parities. These are e bounds, not general a bounds.

## 4. Complete arbitrary-height pure smooth branch exclusion (M/C)

Suppose 3 absent from D5, e=4u, u odd (in particular 4|a in the original H2). Assume D5 outside fixed 313->157->79 is entirely pure, equivalently X=e-1. Assume all prime divisors of u<=97. No assumptions on h, branching, depth, or number of roots/leaves.

For a 3-free pure forest, every p is 1 mod3 and every h is odd. Each leaf is a prime 2^h-1 with h odd >=3. Choose one child per internal vertex to partition into upward paths. A chain step p->q upward has q>=2p-1, and (q+1)/q <= (p/(p-1))*((q-1)/q); telescoping bounds a path starting at leaf p by (p+1)/(p-1). Distinct leaves have distinct h. The possible h=3,5 contribute at most 4/3 and 16/15; the rest are bounded by the product over all odd h>=7, at most 1/(1-1/48) since sum 2^(1-h)=1/48 and prod(1-x)>=1-sum x. Thus the entire pure forest F<=1024/705<2^(27/50) (last comparison by integer powers).

Each q|u forces the complete nonbase pure forest of Q=(5^(4q)+1)/626; its F is exactly 2^ceil(log2 Q)/Q. Of all odd q<=97, H2's d=12,20,28 filters exclude q=3,5,7; eleven more fail the pure envelope by exact integer powers: 13,19,23,29,37,43,47,61,71,79,89. For the remaining ten, the following chains force an ordinary prime 2 mod3 into D5 and hence supply 3 there, impossible. The first entry divides Q; each subsequent entry divides the previous prime plus one. All entries before the last are certified primes. The last entry is odd, 5-free, 2 mod3, so even if composite it has an ordinary prime factor 2 mod3.

    11: Q_11=9080418348371887359375390001 -> 4540209174185943679687695001 -> 170398682912111
    17: 137
    31: Q_31=(5^124+1)/626 -> 1949
    41: 2953 -> 211 -> 53
    53: 24452081
    59: 1889
    67: Q_67=(5^268+1)/626 -> 83
    73: 38907833
    83: 2058554713 -> 4157
    97: 8761354357601

For the huge roots and q11 child, recursive Pocklington certificates are supplied. If F divides n-1, all prime factors of F are proved prime, F^2>n and for each prime r|F there is a base z with z^(n-1)=1 mod n and gcd(z^((n-1)/r)-1,n)=1, then n is prime: each prime divisor p of n has r^v_r(F)|p-1 by the order argument, hence F|p-1, so p>sqrt(n). The certificate verifier checks every premise with exact integers. Trial division used for small nodes. SymPy was used only in optional discovery, not as proof. This completely excludes e>=41: every possible prime q of u is excluded, hence u=1,e=4. The smoothness and purity hypotheses are extra; no claim that all H2 solutions satisfy them.

## 5. Consequence for a and remaining gap (O)

The published divisor-chain cap in reports/divisor_chain_cap_20261202/README.md gives, for a=2s with s odd, Omega(s)>=R2(X), the bound a<=2(2Y+1)^R2(X). Combining it with the e cap E=10^2031 in section 3 yields a<=(2*(6E+1)^E) in that additional subclass, because Y<3X<=3e and R2(X)<=X<=e. This is a conditional corollary using an existing theorem (not re-proved here). It is not the original H2. For a divergent sequence with e supported on a fixed finite set and bounded distinct q-power charges, e must remain bounded; if e diverges with fixed support then some q-power chain has unboundedly many distinct charges. If e diverges through ever larger prime factors, the fixed-q multiplicity bounds alone do not exclude it. Even bounded e leaves the general binary multi-path divergence problem open. No global cap on a or X and no official submission.

## 6. Reproduction and verification scope

Python 3.10+ standard library: bash RUN.sh. All four output JSONs reproduced byte-for-byte. 576 bounds, 2016 groups, 7776 circular gaps, 155 exact packet ceilings; pure smooth proof: 24/24 primes excluded, 38 primality nodes (6 Pocklington and 32 exact trial-division), 64 Pocklington witness checks. No Lean/lake executable was present; new kernel-accepted declarations=0, axiom audit not run. The paper arguments and exact finite certificates are distinct from Lean formal proof. discover_pocklington.py is optional SymPy-based certificate discovery only. Original H2 remains open. No assignment, lease, beat, note or official submission changes.
