# Erdős 1052 — Fermat-factor orders and multiplicity bounds uniform in the outer dyadic valuation

2026-12-03 JST. M = mathematical proof, C = exact arithmetic regression, P = uncompiled Lean candidate, O = open. Original H2 is NOT solved. No GitHub API, fetch, push, PR or remote ledger operations. Pinned target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`, saved definition b4cacd7f1dd8fc29de375938c713eb77fdb3a623, parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. The immediately preceding `erdos1052_cyclotomic_parity_20261203` README and its full RUN.sh were inspected and replayed with marker ALL_CYCLOTOMIC_PARITY_CONTROLS_REPRODUCED; the preceding binary_packet proof was also reviewed. Those results are inputs, not new counts. Concurrent and literature-wide novelty not verified.

## 1. Setting and elementary inputs

Let a,e>0 and P be a finite set of distinct ordinary primes (not 2 or 5) satisfying the unchanged unitary-perfect balance

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p.     (E)

Write a=b*u with b=2^t, t=v2(a), u odd. Unique ordinary-prime supply partitions P into binary and five source forests D2,D5. Put X=v5(2^a+1)+sum_D2 v5(p+1), so X<=e, and F(S)=prod_(p in S)(p+1)/p. Then F(P)<2. For every factor C_v=Phi_(2v)(2^b), v|u, its ordinary root primes have disjoint complete descendant forest S_v. Let T_v=v5(C_v)+sum_S_v v5(p+1), H_v=sum_S_v v2(p+1). Exactly

    F(S_v)=2^H_v 5^T_v/C_v,   sum_(v|u) T_v=X.

This includes v=1, with C_1=2^b+1. We use the notation C=X-T_1 for the available nonbase charge, not a cyclotomic factor. All such charges are nonnegative integers. The main case is u=q^m for an odd prime q and m>=1. In that case the factors beyond the base are precisely

    Q_j = (2^(b*q^(j+1))+1)/(2^(b*q^j)+1),  j=0,...,m-1.

A packet with T=0 is pure. With d=b*q^j, the bounds 2^(d(q-1)-1)<Q_j<2^(d(q-1)) and 1<F(S)<2 force H=d(q-1), giving

    F(S)=(1+2^-d)/(1+2^(-dq)).                         (A)

In particular, for d>=2, all its ordinary vertices exceed 2^d. Every leaf is a Mersenne prime 2^h-1 with h prime, h>=d+1. If no leaf has h=d+1, distinct leaf exponents are odd >=d+2. Each upward path from a leaf ell obeys p_i>=1+2^i(ell-1), with product at most (ell+1)/(ell-1) by telescoping. Every vertex is above a leaf; counting overlaps only enlarges the upper bound. Thus F(S)<=1/(1-(2/3)*2^-d). But (A) is >=1/(1-2^-d+2^(-2d)), strictly larger for d>=2. Hence

    pure and d>=2  =>  d+1 is prime and 2^(d+1)-1 is a leaf.    (B)

This is the forced-leaf theorem from the binary_packet report. The contrapositive for composite d+1 is the only main forest input here.

For q=3 and t>=2, all the packets are charged. For completeness, a pure packet would have H=2d and each leaf charge >=d+1, so exactly one leaf ell=2^(d+1)-1. It is one unary chain; its sole root is 2^(2d)-2^d+1. The chain multipliers are powers of 2 with total exponent J=d-1. Iterating p_i=2^h_i p_(i-1)-1 shows that its root equals ell*2^J-A, with A a sum of distinct 2-powers at positions J-s_i for increasing cumulative exponents s_i. Substituting the root gives A=2^J-1, so every step has h_i=1. Hence p_i=2^i(ell-1)+1 for 0<=i<=d-1. For d=b*3^j>=10, d is not divisible by 5, ord_11(2)=10, so ell-1=2*(2^d-1) is nonzero modulo 11. One of i=0,...,9 yields 11|p_i; p_i>11. The remaining possible d=4,8 fail via p_2=121 or ell=511=7*73. Thus m<=C for q=3 in this case. This is a prior result, re-proved here for this family to avoid using a general one-leaf assertion.

### Base charge in the relevant original H2 branch

For t>=2, b>=4, the base 2^b+1 is 5-free and 2 mod 3. One of its ordinary root primes is 2 mod 3, so its forest includes 3. Thus e even by unique supply; F(S_1)>=4/3. Original H2 implies t>=20 in this branch and 8 does not divide e. For e=2 mod 4, the five source contains 13->7; for e=4 mod 8 it contains 313->157->79 (verified by modular arithmetic and supply). Therefore F(D5)>=320/313. If T_1=0 then H_1=b+1 and F(S_1)=2/(1+2^-b), and F(S_1)F(D5)>2 for b>=8, contradiction. If T_1=1 then H_1<=b-2 gives F(S_1)<5/4, while H_1>=b-1 gives F(S_1)>2. Both impossible. Thus T_1>=2 and C<=X-2 for the original high-dyadic H2 branch. This uses the elementary alternative in the previous report, not Graham's classification.

## 2. M1: one more dyadic valuation suffices

Assume t>=2 and u=q^m. Set k=v2(t). Let F_k^*=2^(2^k)+1 denote the k-th Fermat number, not an abundance product. For k=0 choose r_0=3; for every k>=1 choose a prime divisor r_k of F_k^* with r_k=2 mod 3. Such a divisor exists since F_k^* is 2 mod 3. Then r_k|2^t+1 (since t/2^k is odd), and ord_(r_k)(2)=2^(k+1). In particular r_k-1<=2^(2^k).

If q != r_k, put h=ord_(r_k)(q), 1<=h<=r_k-1. At j=h,2h,... we have r_k|b*q^j+1 and b*q^j+1>r_k. By (B), all those packets are charged. Of j=0,...,m-1 there are floor((m-1)/h) such indices. Since the total available charge is C, this number <=C. Equivalently m<=(C+1)*h. If q=r_k and k=0, use q=3 above (m<=C). If q=r_k and k>=1, then t is even and q=2 mod 3. Every odd j has b*q^j+1=0 mod 3, greater than 3, hence is charged. This gives m<=2C+1<=(C+1)*(r_k-1). We have proved

    m <= (C+1)(r_k-1) <= (C+1) 2^(2^k).                 (1)

In original H2, replace C+1 by X-1. In particular m can diverge with X bounded only if v2(t) tends to infinity. This removes the dependence on the odd part of t in the previous multiplicity bound.

Separate simple improvements: q=3 gives m<=C; q=2 mod 3 gives m<=2C+1 for all t>=2 (and m<=2C for t odd, since even j are charged); if t is odd and q=1 mod 3 every j is charged, m<=C.

## 3. M2: simultaneous odd-order obstruction at arbitrary Fermat levels

For any integer N>=0 choose one r_s as above for each 0<=s<=N. All r_s are distinct by the standard Fermat identity prod_(s=0..N)F_s^*=F_(N+1)^*-2, implying pairwise coprimality. Define

    L_N=max_(0<=s<=N)(r_s-1), M_N=prod_(0<=s<=N)r_s.

If m>(C+1)L_N, (1) implies k>N. Hence t is divisible by 2^(N+1), so b=2^t is 1 modulo every r_s. The case q=r_s is impossible: q=3 or q=2 mod 3 gives m<=2(C+1)<=(C+1)L_N. For each s let h=ord_(r_s)(q). If h is even then q^(h/2)=-1 modulo the prime r_s. At j=h/2+l*h, l>=0, the number b*q^j+1 is divisible by r_s and strictly greater than r_s (b>=2^(2^(N+1))>F_s^*). All these packets are charged. If m>(C+1)L_N then the C+1 indices with l=0,...,C are all <m, a contradiction. Thus h is odd. We have the general theorem

    m>(C+1)L_N  =>  2^(N+1)|t, gcd(q,M_N)=1,
                     ord_(r_s)(q) odd for every 0<=s<=N.       (2)

Equivalently q^o_s=1 mod r_s for o_s=(r_s-1)/2^v2(r_s-1). This equivalence uses only Lagrange's theorem. No claim that every such odd-order q can yield pure packets or genuine solutions.

By cyclicity of the multiplicative group of a prime field, exactly o_s of the r_s-1 unit residues satisfy this equation. The Chinese remainder theorem therefore gives the exact fraction of reduced residue classes modulo M_N permitted by (2):

    prod_s o_s/(r_s-1) = 2^(-sum_s v2(r_s-1))
                          <= 2^(-(N+1)(N+2)/2).              (3)

The last bound follows from ord_(r_s)(2)=2^(s+1). This is a residue-class density, not a density of H2 solutions or a proof of finiteness of candidate primes. It strengthens the fixed level statement to arbitrarily many pairwise coprime moduli. For a hypothetical sequence with bounded X and m->infinity, every fixed N satisfies (2) eventually. A fixed huge q might satisfy every resulting condition; this argument does not show that it cannot.

## 4. M3/C: six explicit Fermat levels, with a uniform threshold

Take r_0,...,r_5=(3,5,17,257,65537,641). All are primes, each r_s|F_s^*, and r_s=2 mod 3 for s>=1. The primary audit confirms these by trial division and modular powers. Note that using a divisor of F_5^* rather than its full magnitude avoids worsening the maximum modulus: L_5=65536.

Let M=3*5*17*257*65537=4294967295=2^32-1. For these levels the theorem gives, in the original H2 branch,

    m>65536*(X-1)  =>  64|t, q=1 mod M, q^5=1 mod 641.     (4)

The first five prime fields have 2-power group order, so odd order means identity. The last has r_5-1=640=2^7*5. The exact residue-class fraction among units modulo 641*M is 2^-38 (sum of the six 2-adic valuations is 1+2+4+8+16+7=38).

Because q is odd, write q=1+2*M*l, l>=1. The five fifth roots of unity modulo 641 are 1,357,472,531,562; the corresponding l residues modulo 641 are 0,20,188,363,552. The least positive l is 20. Hence (4) implies

    q>=1+40*M=171798691801.                              (5)

Consequently **every** q<171798691801 has m<=65536*(X-1), uniformly in t. This is an exact range consequence of the general theorem, not an enumeration of a or e. It neither bounds q above nor asserts that the lower-bound integer is prime.

For example H2 t=20 uses k=2 (r=17), giving m<=16*(X-1); t=24 uses k=3 (r=257), giving m<=256*(X-1). No upper bound on a follows because t or q may still grow.

## 5. Additional uniform multiplicity criterion with non-Fermat moduli

If an auxiliary odd prime r!=q has h=ord_r(q) even and 2 belongs to the cyclic subgroup generated by q modulo r, then for every t there is a congruence class of j modulo h with 2^t q^j=-1 mod r. To ensure compositeness rather than just divisibility, restrict to j>=J, where J>=1 and b*q^J+1>r. For the uniform choice J depending only on q,r one may use 4*q^J+1>r (t>=2). Among any h successive indices j>=J there is a charged packet, by (B), so

    m <= J+(C+1)*h-1.                                  (6)

If m<=J the same inequality is immediate. This is useful for any fixed q for which a certificate r is found, without imposing any bound on t. In particular all q not congruent to 1 modulo 8 have an elementary such certificate (Legendre symbol supplementary laws):

* q=3 or 5 mod 8: q+2=5 or 7 mod 8. If every prime factor r of q+2 satisfied (-2/r)=1, all would be 1 or 3 mod 8, forcing their product (with multiplicity) to be 1 or 3 mod 8. Contradiction. Pick r with (-2/r)=-1. Then q=-2 mod r has even order and 2=-q belongs to its subgroup.
* q=7 mod 8: q-2=5 mod 8. If every prime factor r satisfied (2/r)=1, all would be 1 or 7 mod 8, impossible. Pick r with (2/r)=-1. Then q=2 mod r and has even order.

In both cases r<=q+2, r!=q, J=1 works since b>=4. Thus m<=(C+1)*(r-1)<=(C+1)*(q+1). For q=1 mod 8 the same argument is not claimed; the Fermat-level conditions and any individually certified r remain applicable. This criterion complements the previous theorem; it does not supply a uniform bound independent of q on the remaining class.

## 6. Verification and status

The stdlib-only `audit.py` and independently organized `verify.py` check modular order and primality of the six explicit moduli, their Fermat divisibilities, the CRT classes and minimum l, modular progression counts for sampled t,q,j, and the additional q±2 criterion. They also exhaustively check the counting implication on small synthetic progression lengths. No extrapolation from finite tests is used to prove (1)-(3) or (6). `RUN.sh` compares both JSONs, verifies SHA256 hashes, and optionally invokes Lean in a supplied Mathlib project. `FermatOrderArithmetic.lean` contains standalone elementary arithmetic candidates (progression count, compositeness witness, parity and threshold sublemmas). It does not formalize the forest or entire number-theoretic theorems; no Lean/lake executable available here, so new kernel-accepted declarations=0; no axiom audit executed. No sorry or custom axioms are intended.

Prior sources: `erdos1052_binary_packet_20261203/README.md` §§1-5, `erdos1052_cyclotomic_parity_20261203/README.md` §§1,5-6 (local saved reports). Original problem: https://www.erdosproblems.com/1052. Assigned target: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. For the new results, only the elementary Fermat identity, prime field order theory, CRT and in (6) the standard supplementary laws of quadratic reciprocity are used. No current GitHub communication.

O: the original H2 absolute a bound is still open. X itself may diverge; even with bounded X and bounded m, t or q may diverge. For m unbounded and bounded X we now have (2) at every fixed level, but neither a contradiction nor a uniform global q or t bound. No complete proof or solved-claim submission is warranted.
