# Erdős 1052 — two-level source cap without a transfer or leaf bound (2026-12-02 JST)

Status M: conditional paper theorem; C: exact finite checks; P: uncompiled Lean arithmetic candidates; O: original H2 remains open. Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. No official submission, note, beat, or lease change. This work follows the user's request to prioritize actual upper bounds and not merely increase lower bounds.

## Inputs and precise condition

Start index blob 8081242b52c9be73944b47410aaa35d8b4eaee7e, ledger 327564692a6362b4b2fc722f60eeed818b2122af. Read parent at a281424dd2b3c2298ce896065a48a01f50f853e5, blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8; PR #42923 merged, merge commit cc913ee9e59872de1983bc519cb412219c9a636f. The pinned H2 type agrees with integrated target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Manual phases 4–9 and previous automated work checked via the index/ledger, not recompiled. The signed primitive half report was read at blob a369e420d3f7847e8016839632088ca96e6f57ec; transfer-prefix report at 2ce332eaa048e7fb6d6ba615feebd55f44cf8c89.

Use exact balance (E), a,e>0 and ordinary prime set P (distinct primes excluding 2,5), and all hypotheses of original H2. Every ordinary prime has exactly one supplier (one of 2^a+1, 5^e+1, or p+1 with p in P), and appears there to exponent one. Descendants strictly decrease. For any positive integer z define R_H(z) as the number of distinct prime divisors p>H other than 2,5. In addition to H2, assume condition C_H:

* R_H(2^a+1)<=1.
* If 2^a+1 is itself prime and >5, then R_H(2^a+2)<=1.

No bound on e, X, number of leaves, depth, or total ordinary primes is imposed. The second clause only concerns a prime source; it is weaker than requiring a single high path throughout the forest. Condition C_H is **not** established for all H2 solutions.

## Theorem M1 (paper): explicit conditional upper bound

For any integer 3<=H<=2^21 put L=floor((H-1)/2). Under H2 and C_H,

    a <= max(10,L^2+1).

Sharper branches: odd a => a<=L^2; a=2s with s odd => a<=max(10,L); 4|a => a<=L^2+1.

### Primitive packet order

Write a=b*u with b a power of 2, u odd. The exact polynomial factorization is 2^a+1=prod_{d|u} Phi_(2bd)(2). Every ordinary prime p dividing Q_d=Phi_(2bd)(2) has ord_p(2)=2bd: the order divides 2bd but not bd, so is 2bc for some c|d. If c<d, p divides 2^(bc)+1, the product of packets indexed by divisors of c, and also Q_d. This would give p^2|2^a+1, contrary to unique supply. Different packets have disjoint ordinary support. Each Q_d>1, since the absolute value of every complex factor 2-zeta is >1 for primitive roots zeta of order >=2. Thus ordinary factors of a packet are >=2bd+1. If b!=2, the source is 5-free (ord_5(2)=4), so every packet contains an ordinary prime.

### Odd-source lemma (also applies below a parent)

Let m be positive odd and assume all prime factors of 2^m+1 occur as ordinary distinct primes supplied by the same source, possibly as the odd part of an ordinary parent's successor. In its descendant closure, 3 has no additional supplier. Consequently every prime other than 3 in this closure is 1 mod 3: otherwise its successor is another multiple of 3. The parent itself is not in this descendant closure. The source contains 3, never 5, and 3 does not divide m (otherwise 9 divides the source).

For any odd prime q>=5 dividing m, Q_q=(2^q+1)/3 is squarefree, >1, and has no factor 3 or 5. It cannot be prime. If prime, Q_q=1 mod3, while Q_q+1 has v2=2 and v5=0 (Q_q=3 mod8; 2^q+4 is nonzero mod5). All ordinary prime divisors of Q_q+1 are 1 mod3 and none is 3. This gives Q_q+1=4*prod(children)=1 mod3, contradicting Q_q+1=2 mod3. Hence Q_q has at least two ordinary prime divisors; each has order 2q and is >=2q+1. If R_H(2^m+1)<=1, all q|m satisfy q<=L. If m is prime this bounds m. If m is composite, choose its smallest prime factor q and d=m/q>=q. The two distinct packets Q_d and Q_m each contain an ordinary prime of order 2d and 2m, respectively. If d>L, both primes are >H, contradiction. Thus d<=L, m=d*q<=L^2. For m=1 the same bound is automatic. The proof uses no bound on m in advance. It is equally valid when the source is 2^a+1 itself or the odd part of a successor p+1, provided that unique supply holds.

### Apply to all dyadic branches of a

If a is odd, apply the odd-source lemma with m=a.

If a=2s, s odd, use the earlier signed primitive half theorem (paper, not new K): for s>=7 the packet Phi_(4s)(2) contains two coprime factors >1, neither divisible by 5, under the established source-five cap and 25 not dividing s. Each contains an ordinary prime of order 4s=2a. Condition C_H forces 2a+1<=H. For s in {1,3,5}, a<=10. This uses the published signed half theorem; it is not a new proof of that theorem.

If 4|a, the exact H2 parent excludes v2(a)=2,...,19, so b>=2^20 and 2b+1>H. If u>1, Q_1 and Q_u supply two distinct ordinary primes >H, impossible. If u=1, every root is ordinary and has order 2a, hence >H. Squarefree source and C_H imply p=2^a+1 is prime. Then p+1=2(2^(a-1)+1). Its odd part supplies 3 and all other ordinary factors exactly once, and all descendants are smaller than p. The odd-source lemma at m=a-1 applies with the second clause of C_H and gives a-1<=L^2. Therefore a<=L^2+1. This handles the pure high-dyadic/Fermat-prime branch without assuming that all sufficiently large Fermat numbers are composite.

These three cases prove the stated upper bound. For arbitrary H>2^21 the argument does NOT eliminate the possibility b<=L, u a large odd prime, and a single prime nonbase packet. Do not extrapolate the bound beyond its stated range.

## M/C2: the entire class C_91 is excluded

For H=91, L=45, M1 gives a<=2026. More precise branches are used to close the class:

* 4|a: the bound a<=2026 contradicts b>=2^20.
* Odd a: each prime q|a is <=45 by the odd-source lemma. The 13 possible odd primes are exactly 3,5,7,11,13,17,19,23,29,31,37,41,43. The audit verifies 9|2^3+1; for q=29,41 the ordinary witnesses 59,83 are 2 mod3; for q=37 the distinct primes 1777,25781083 divide 2^37+1 and both successors supply 7. For the remaining nine q, the quotient (2^q+1)/3 is prime and impossible by the odd-source lemma. Thus a=1. Then 3 is in P and the ratio sigma*(n)/n is at least (1+2^-1)*(1+5^-e)*(1+1/3)>2, contradiction. The seed checks are not a new lower-bound sieve; they exhaust a previously unbounded branch only after the conditional upper-bound argument.
* a=2s, s odd: a<=45. The 11 possible a are exactly 2,6,10,14,18,22,26,30,34,38,42. Complete binary closure was computed by trial division. Six are impossible due to ordinary supply collisions; the other five have (a,X)=(2,1),(6,1),(10,2),(18,3),(22,4). The earlier published transfer-prefix theorem under original H2 proves X>=16 (e>=41,8 not dividing e). It is used here as an input, not re-proved or re-counted. Hence the whole class C_91 is empty, without assuming an upper bound on X or e.

## Verification and limitations

Run `python audit.py > verification.json`; rerun and compare the result. Trial division proves every listed prime and every factorization. The finite audit checks 13 odd seed rows and all 11 even small a values; depth-first exact supply and breadth-first full supplier-count closure independently agree on every row, including all five surviving X and P lists. The universal upper bound itself is a mathematical proof, not a finite extrapolation. No Lean/lake binary in this environment; the arithmetic candidates are uncompiled and have no axiom audit. No new K. The earlier transfer-prefix numerical proof and signed half theorem were read but not independently rerun in this pass.

The central limitation is that C_H is an extra hypothesis. The proof neither bounds H for all solutions nor prevents two very large distinct roots/siblings. It excludes one genuinely unbounded parameter class; it does not prove H2. It must not be reported as a global upper bound or as a claim of historical novelty. Next work should try to derive a universal second-largest-root or successor bound, or rule out the complementary simultaneous growth directly. For arbitrary H, the large-prime odd-part branch with small dyadic part must also be treated.
