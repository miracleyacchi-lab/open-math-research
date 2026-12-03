# Erdős 1052 — all-divisor cyclotomic parity and a transfer-only factor-count bound

2026-12-03 JST. M = paper proof (one refinement uses Graham 1989), C = exact arithmetic regression, P = uncompiled elementary Lean candidate, O = open. Original H2 is NOT proved. No GitHub API, fetch, push, PR, or remote ledger action. Pinned target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` (saved definition b4cacd7f1dd8fc29de375938c713eb77fdb3a623, parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8). Prior binary_packet README, SHA256SUMS and RUN.sh replayed; marker BINARY_PACKET_EXACT_CONTROLS_REPRODUCED. Prior source-curve and saved Fermat-source/packet-charge notes consulted. No literature-wide or concurrent priority claim. The earlier bounds on odd a and some divisor chains may overlap; the present proof uses *all* individual cyclotomic factors and explicitly tracks parity and the radical core.

## 1. Exact allocation

Assume positive a,e, distinct ordinary primes P excluding 2,5, and the unchanged balance

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p.       (E)

Ordinary prime supply is unique with multiplicity one, and each edge p -> q|p+1 descends. The complete ordinary binary and five forests D2,D5 partition P. Put b=2^t, t=v2(a), a=b*u, u odd; X=v5(2^a+1)+sum_D2 v5(p+1). As in the previous work X<=e, and F(P)=prod_P(1+1/p)<2.

Use the entire factorization

    2^a+1 = prod_(v|u) C_v, C_v = Phi_(2v)(2^b).

Every ordinary prime factor of each C_v supplies a complete descendant forest S_v. All S_v are disjoint and partition D2; the C_v need not be coprime at 5, so count the full 5-adic valuations separately. Set H_v=sum_(p in S_v)v2(p+1), T_v=v5(C_v)+sum_(p in S_v)v5(p+1). Then

    F(S_v)=2^H_v 5^T_v/C_v, sum_(v|u) T_v=X.             (1)

A pure factor has T_v=0. For C_v>1, purity implies nonempty S_v and 1<F(S_v)<2. No prime cutoff is imposed, no maximum leaf or depth is assumed.

## 2. M1: parity determines exact pure abundance for each individual factor

Take v>1. Write R=rad(v), s=v/R, I={q:q|R}, k=|I|, d=b*s, x=2^(-d). Thus 0<x<=1/2. For J subset I let n_J=prod_(q in J)q, n_empty=1. The cyclotomic Moebius identity gives

    C_v / 2^(b*phi(v)) = prod_(J subset I) (1+x^n_J)^((-1)^(k-|J|)).

Indeed the only nonzero Moebius terms in Phi_(2v)(z)=prod_(f|v)(1+z^f)^mu(v/f) correspond to f=s*n_J; the powers of z extract degree phi(v). Let A=prod_(|J| odd)(1+x^n_J), B=prod_(|J| positive even)(1+x^n_J), D=A/B, and W=(1+x)/D. Then the normalized C_v is W for k even and 1/W for k odd.

Here 1<D<=1/(1-S), S=x^3/(1-x^2). To see strict D>1, let p=min I. Every positive-even subset has n_J>=3p (if none, B=1); n_J are distinct odd integers. For any list of nonnegative z_i with sum Z<1, prod(1+z_i)<=1/(1-Z), since prod(1-z_i)>=1-Z and 1+z_i<=1/(1-z_i). Thus B<=1/(1-x^(3p)/(1-x^2))<1+x^p<=A. The strict inequality follows from x<=1/2 and p>=3: x^(3p)/(1-x^2)<= (4/3)*x^p/64 < x^p/(1+x^p). Also A<=1/(1-S), B>=1. Therefore

    1+x-x^3/(1-x) <= W < 1+x <= 3/2, W>1.             (2)

For W>1 use x^2/(1-x)<=1/2. Since H_v is integer and F(S_v) between 1 and 2, (1) yields for every pure v>1

    k odd: H_v=b*phi(v), F(S_v)=W;
    k even: H_v=b*phi(v)+1, F(S_v)=2/W.                (3)

The strict upper/lower dyadic magnitude inequalities justify the integer choices, independent of how C_v factors into ordinary primes.

## 3. M2: odd parity forces a common leaf at each fixed core s

Suppose k odd and pure, d>=2. By (2) and (3) every p in S_v has p>2^d. Leaves are Mersenne primes ell=2^h-1, h prime, h>=d+1. If the exponent d+1 is absent, all distinct h are odd >=d+2. The unique-parent path envelope from the prior binary_packet proof gives F(S_v)<=1/(1-(2/3)*x). But x<=1/4, so

    W >= 1+x-x^3/(1-x) >= 1+(11/12)*x
      > 1+(4/5)*x >= 1/(1-(2/3)*x).

Here x^2/(1-x)<=1/12 and (2/3)/(1-(2/3)*x)<=4/5. Contradiction. Thus ell=2^(d+1)-1 is forced as a leaf. In particular pure odd-parity factors require d+1 prime; for odd d>=3 impossible.

For d=1, b=s=1, a odd. The base factor C_1=3 supplies 3, so 3 is not in S_v. If 7 absent, all leaves have odd exponent >=5 and the same path envelope gives F<=12/11. But W>=5/4 by (2) at x=1/2. Hence 7 is forced. This argument uses disjointness from C_1 and applies to actual (E), not to an isolated cyclotomic factor.

Consequently for each *fixed* s there is at most one pure odd-parity packet v=s*rad(v). Two distinct such packets would share the same forced ordinary leaf. This is a restriction on all divisors, not only one chosen chain. The path envelope is proved as follows: any vertex lies on at least one upward leaf path p_i>=1+2^i(ell-1); its factor product is bounded by (ell+1)/(ell-1) by telescoping. Multiplying over leaves and using prod(1-z_i)>=1-sum z_i gives the asserted envelopes. No assumption about the actual total number of leaves.

## 4. M3: even parity consumes a large fraction of the abundance

For even k, (2)-(3) give F(S_v)>2/(1+x). For b>=2 this is >=8/5, so at most one even-parity packet is pure; two would have product >64/25>2.

For b>=4, the base C_1=2^b+1 is 5-free and 2 mod 3, with an ordinary factor p=2 mod 3. Thus its descendant forest contains 3. It is disjoint from every nonbase packet. Since F(S_1)>=4/3, an even-parity pure packet would give F(P)>(4/3)*(8/5)>2. All even-parity packets are charged. For b=2 and e odd, 3 is instead sourced by 5^e+1; the same conclusion holds.

For b=1, the base contains 3. If s>1 then d=s>=3 and even-parity purity would give F>16/9, impossible together with base F>=4/3. Odd-parity purity for s>1 is impossible by M2. At s=1 there is at most one odd-parity pure packet, and any even-parity pure packet has F>4/3; two even-parity packets, or one even and one odd, are impossible with the base F>=4/3 (odd W>=5/4). Thus at most ONE nonbase pure packet in the entire odd-a case. If additionally e=2 mod 4, 13 divides 5^e+1 and supplies 7. No binary nonbase packet contains 3 or 7. All such pure packets at s=1 would have F<=12/11, contrary to their above lower bounds. So there are none in this subcase.

## 5. M4: lower bound on the base charge (Graham input; elementary H2 alternative)

For b=2, C_1=5 so T_1=1 (S_1 empty). For b>=4, T_1>=2. If T_1=0, (1), F(S_1) in (1,2), and 2^b<C_1<2^(b+1) imply H_1=b+1. Hence 2^b prod_(p in S_1)p would be unitary perfect with squarefree odd part. Graham's 1989 classification gives only 6,60,87360 with 2-exponents 1,2,6. A power of two b>=4 is none of these. Source: S.W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27(4), 317–322, theorem p.317, https://www.fq.math.ca/Scanned/27-4/graham.pdf, page 1 visually checked; DOI 10.1080/00150517.1989.12429544.

An elementary alternative covers the actual high-dyadic H2 branch without that classification: H2 t>=20 when b>=4, e even (base supplies 3), and 8 does not divide e. Then D5 includes 13->7 for e=2 mod 4 or 313->157->79 for e=4 mod 8. In either case F(D5)>=320/313. If T_1=0, F(S_1)=2/(1+2^-b), so F(S_1)F(D5)>2 for b>=8. This contradicts (E).

If T_1=1, F(S_1)=2^(H_1-b)*5/(1+2^-b). For H_1<=b-2 it is <5/4<4/3 (base contains 3); for H_1>=b-1 it is >=(5/2)/(1+1/16)>2. Thus T_1>=2. The elementary high-dyadic version uses no external classification and is sufficient for the original H2 branch.

## 6. M5: exact core count and strengthened multiplicity/divisor bounds

For u>1 write u=prod_(i=1..r) q_i^m_i, m_i>=1. Put tau=prod(m_i+1), Pm=prod m_i, and

    C_odd=Pm - indicator(r even)*prod(m_i-1).

A possible core s=v/rad(v) has exponents j_i in [0,m_i-1]. Its support must be included in rad(v); each index j_i=0 can independently be added or not. An odd nonempty radical is possible except precisely when every j_i>0 and r is even. There are C_odd such cores. By M2, at most C_odd pure odd packets in total. By M3, at most 1 pure even packet for b=2 (0 if e odd), and 0 for b>=4. Counting the remaining charged packets against X-T_1 gives

    b=1: tau(u) <= X+2; if e=2 mod 4, tau(u)<=X+1.
    b=2: tau(u)-C_odd <= X+1; if e odd, <=X.
    b>=4: tau(u)-C_odd <= X-1.                        (4)

The b>=4 conclusion uses Graham for all positive balances, or the elementary M4 alternative for H2. For u=1 only base estimates apply; all factor-count claims below with r>=2 are vacuous. Since C_odd<=Pm, (4) implies for b>=4 and r>=2

    Omega(u)=sum m_i <= X-2,   2^r <= X.

For b=2 and r>=2, Omega(u)<=X and 2^r<=X+2; if e odd improve to Omega(u)<=X-1 and 2^r<=X+1. These follow from tau-Pm being the sum of all proper-subset products, containing 1 and all m_i if r>=2, and >=2^r-1. For b=1, tau<=X+2 also yields Omega<=X+1. If r=2, C_odd=m1+m2-1, so tau-C_odd=m1*m2+2: in high-dyadic case m1*m2<=X-3. This improves the preliminary bounds stated before M4.

A direct elementary quadratic divisor bound for r>=2: D=tau-Pm, D-1>=Pm/m1+Pm/m2>=2sqrt(Pm) (product of these two terms is >=Pm). Hence tau<= (D+1)^2/4. In high-dyadic H2, tau(u)<=floor(X^2/4), no bound on t or any q_i assumed.

## 7. M6: nested mixed-base obstruction (simpler independent deduction)

For d=b*q^j*v0, v0>1 odd and coprime to q, c=b*q^j, Q(c,q) divides Q(d,q), where Q(d,q)=(2^(dq)+1)/(2^d+1). This follows by the same cyclotomic factorization: the factors of Q(c,q) are included in the larger product. If the larger packet is pure, the smaller one is pure and its forest is contained in the larger. But for x=2^-c<=1/2 and q>=3,

    F_small-1=(x-x^q)/(1+x^q) >= (x-x^3)/(1+x^3) > x^3 >= 2^-d > F_large-1.

The strict rational inequality follows from x^2<=1/4: x>2x^3+x^6. Contradiction. Therefore every mixed-base step is charged. Introduce two distinct odd primes at the start of a divisor chain, then every step except possibly the first is charged. This independently gives Omega(u)<=X+1 (with base charge, improved accordingly), with no bound on t. It does not cover a single-prime-power u=q^m.

## 8. Status and remaining obstacle

With X bounded, every odd part having >=2 distinct prime factors has bounded multiplicity and number of divisors, now even with t unbounded. Combined with the previous multiplicity result for fixed t, the unresolved possibilities include unbounded t, unbounded individual odd primes, a single-prime-power odd part with unbounded t and multiplicity, and unbounded X. Even bounded factor count does not bound actual prime sizes or a. There is no uniform bound for original H2 yet.

`audit.py` independently checks exact normalized cyclotomic magnitudes and parity, all-divisor factorizations in a finite range, the core count, charge-count arithmetic and known actual balances. `RUN.sh` replays and checks SHA256SUMS. The finite controls do not prove the universal theorems; the mathematical arguments above do. `CyclotomicParityArithmetic.lean` contains elementary inequalities only, no sorry or custom axioms intended; not a formalization of the entire forest proof or Graham theorem. No lean/lake executable available; zero new kernel-accepted declarations. Original target remains open, no official submission. The saved source-curve and binary_packet notes remain inputs, not new counts.
