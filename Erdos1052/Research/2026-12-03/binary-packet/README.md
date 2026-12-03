# Erdős 1052 — pure binary packets, forced Mersenne leaves, and odd-exponent multiplicity bounds

2026-12-03 JST. M = mathematical proof; C = exact arithmetic regression; P = uncompiled Lean candidate; O = open. Original H2 is NOT solved. No GitHub API, fetch, push, PR, or remote ledger operation. Pinned target from the saved research: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` (definition b4cacd7f1dd8fc29de375938c713eb77fdb3a623, parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8). Previous source-curve archive was replayed successfully; no new counts claimed for it. Saved November 29 infinite-limit/escaping-parents report and December 2 packet-charge-orbit report were consulted. The overlap with all prior local/remote research is not completely known; in particular odd-a divisor-count restrictions were already under study. No literature-priority claim.

## 1. Setting and packet decomposition

Suppose positive a,e and distinct ordinary primes P (excluding 2,5) satisfy

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_(p in P)p.  (E)

Every ordinary prime has unique supply, with multiplicity one. Edges p -> r for ordinary r|p+1 strictly decrease. D2,D5 are the disjoint complete ordinary forests supplied by the binary and five sources. Put w=v5(2^a+1), X=w+sum_D2 v5(p+1), a=b*u, b=2^t, u odd. Prior exact identities give X<=e, and bounded X implies bounded e (previous source-curve report, Section 3). No upper bound on X or t is assumed here.

For d>=1 and an odd prime q with dq|a and a/d odd, set

    Q(d,q)=(2^(dq)+1)/(2^d+1), N=d(q-1).

This integer divides the binary source. The packet consists of the complete forest S of ordinary source roots dividing Q, including all their descendants; no two ordinary source factors may share a vertex or multiplicity, by (E). Write T=v5(Q)+sum_S v5(p+1) for its charge. A pure packet means T=0, not merely no 5 in its source. Then Q is the product of its roots, S is nonempty (Q>1), and all vertex factors have p+1=2^h product(children), h>=1. Let H=sum_S h. Cancellation gives F(S)=prod_S(1+1/p)=2^H/Q. As 1<F(S)<2 and 2^(N-1)<Q<2^N (because Q=2^N(1+2^-dq)/(1+2^-d)), necessarily H=N. Hence

    F(S)=(1+2^-d)/(1+2^-dq).                                   (1)

For a fixed d, different odd primes q with dq|a give disjoint ordinary packet forests: gcd(2^(dq)+1,2^(dr)+1)=2^d+1 for q!=r, so a common ordinary factor of their quotients would contradict squarefreeness of the entire binary source. For b=2^t and all q|u, j=0,...,v_q(u)-1, the selected quotients Q(b*q^j,q) have product dividing 2^a+1, INCLUDING multiplicity at 5. Indeed with x=2^b, x^u+1=prod_(v|u) Phi_(2v)(x) for odd u, and Q(b*q^j,q)=Phi_(2 q^(j+1))(x). These are distinct factors of that polynomial product. The ordinary forests therefore are disjoint and the sum of all their charges is <=X. The same charge inequality holds for a single nested divisor chain from b to a by telescoping the successive Q. No independence or coprimality at 5 is assumed.

## 2. M1: forced Mersenne leaf for every pure packet

For d>=2, all p in S satisfy p>2^d by (1), since 1+1/p<=F(S)<1+2^-d. A leaf ell has ell=2^h-1 prime, hence h prime (factor 2^h-1 if h is composite), and h>=d+1. In particular h is odd. For every leaf-to-root path p_0=ell,p_1,...,p_k, we have p_j>=1+2^j(ell-1). The bound telescopes:

    prod_(j=0..k)(1+1/p_j)
        <= (ell+1)*2^k/(1+2^k(ell-1)) < (ell+1)/(ell-1).

Every vertex lies on at least one such path. Multiply the path bounds over the leaves; overlap only increases the product. Thus F(S)<=prod_leaves (1-2^(1-h))^-1. If the h=d+1 leaf is absent, all distinct h are odd and >=d+2; their finite geometric sum is at most (2/3)*2^-d. Using prod(1-z_i)>=1-sum z_i for nonnegative z_i<1, obtain F(S)<=1/(1-(2/3)*2^-d). But with x=2^-d in (0,1/4], (1) gives F(S)>=(1+x)/(1+x^3)=1/(1-x+x^2), strictly larger because x^2<x/3. Contradiction.

Therefore a pure packet with d>=2 necessarily contains the leaf 2^(d+1)-1, so both d+1 and 2^(d+1)-1 are prime. In particular d odd >=3 is impossible. This is an all-size result and does not require any bound on the number of leaves or on h.

For d=1 in an actual balance, 3 is already a binary root (2^1+1 divides 2^a+1); by unique supply it cannot be in the packet. If leaf 7 is also absent, every leaf exponent h is odd >=5, so sum 2^(1-h)<=1/12 and F(S)<=12/11, whereas (1) is >=4/3. Therefore every pure d=1 packet must contain leaf 7. This last case uses the actual global balance, not an arbitrary isolated Q.

## 3. M2: no pure packet with a single leaf for d>=3, any odd prime q

By M1 it suffices to consider even d>=4 with ell=2^(d+1)-1 prime. A finite forest with a single leaf is necessarily one unary chain, since every vertex lies above a leaf and parentage is unique. Its sole root equals Q(d,q), necessarily prime. If an odd prime r!=q divides d, put z=2^(d/r). The alternating integer sum Q(d,q)=sum_(i=0..q-1)(-1)^i z^(ri) is divisible by Q(d/r,q)=sum_(i=0..q-1)(-1)^i z^i: reduce powers modulo z^q+1 and use that multiplication by r permutes residues mod q; with r,q odd the resulting signs are exactly (-1)^(ri mod q). The same congruence holds modulo Q(d/r,q), which divides z^q+1. Q(d/r,q)>1 and Q(d,q)>Q(d/r,q) by the strict binary magnitude bounds. Hence primality of Q(d,q) forces d=2^s*q^j for some s,j>=0.

Write the remaining chain multipliers as 2^(h_i), i=1,...,k, with h_i>=1 and J=sum h_i=N-(d+1)=d(q-2)-1. Let s_i=sum_(j<=i)h_j. Iterating p_i=2^(h_i)*p_(i-1)-1 gives

    Q = ell*2^J - A,   A=sum_(i=1..k)2^(J-s_i).

The exponent positions are distinct and <J. From the alternating sum for Q,

    Q=2^N-2^(N-d)+R,  0<R<=2^(N-2d).

For q=3, R=1, and for larger odd q the alternating tail lies strictly between 0 and its leading term. Since ell*2^J=2^N-2^J, we obtain A=2^J-R, and

    2^J-2^(J-d+1) <= A < 2^J,  J>=d-1.

Consequently the top d-1 binary digits (positions J-1 through J-d+1) are all 1. Since A is a sum of distinct powers of two, its increasing prefix charges s_1,... include 1,2,...,d-1, forcing the FIRST d-1 steps all to have h_i=1. Their labels are

    p_i=2^i(ell-1)+1, i=0,...,d-1.

If d>=12 and 5 does not divide d, 2 has multiplicative order 10 modulo 11 (powers checked exactly); ell-1=2(2^d-1) is nonzero modulo 11. Some i=0,...,9 gives p_i=0 mod 11. Since p_i>=ell>11, this contradicts primality. If 5 divides d, the condition d=2^s*q^j forces q=5 and 3 not dividing d. Now 2 has order 12 modulo 13 and ell-1 is nonzero modulo 13. Some i=0,...,11 gives p_i=0 mod 13, again composite. Both indices are within the forced prefix. For remaining even d=4,6,8,10: d=4 forces p_2=121; d=6 forces p_1=253; d=8 would have leaf 511=7*73; d=10 would have leaf 2047=23*89. All composite. This proves M2 for all d>=3 and all odd prime q.

## 4. M3: q=3 packets always charged when d>=3

For q=3, the total 2-charge of a pure packet is exactly H=2d. Every leaf has charge >=d+1 by Section 2. Two leaves would consume >=2d+2, impossible. There is at least one leaf; thus M2 excludes every pure q=3 packet with d>=3. The restriction d>=3 is necessary: d=2,q=3 gives the genuine pure chain 13 -> 7, present when comparing the binary sources of 60 and 87360 (e=1).

## 5. M4: consequences for exponent factorization

Write m_q=v_q(u), omega(u)=number of distinct prime divisors, Omega(u)=sum_q m_q, omega(1)=Omega(1)=0. The first-layer packets Q(b,q) for distinct q|u cannot contain the same ordinary leaf. If pure, they all require the same Mersenne leaf from M1 (or 7 for b=1). Thus at most one is pure; since charged packets each consume >=1 unit of X, omega(u)<=X+1. If a is odd, use any nested prime-factor divisor chain from 1 to a; every step except the first has odd d>=3 and is charged. Hence Omega(a)<=X+1 (related odd-a bounds were already obtained in earlier work; no novelty claim for this inequality).

For q=3 take all 3-power steps starting at b, plus the first layers for the other primes. At most one of all these selected packets can be pure: every 3-layer after its first has d>=3, and all first layers share the forced-leaf obstruction. With m_3=v3(a), this yields

    m_3 + omega(u) - indicator(3|u) <= X+1.

Individually m_3<=X+1; if b>=4 then ALL 3-layers have d>=3, hence m_3<=X. These bounds hold for arbitrary q sizes and arbitrary t.

## 6. M5: explicit multiplicity bound with bounded dyadic valuation and transfer

Use the disjoint prime-power packet families Q(b*q^j,q), j=0,...,m_q-1. Let c_q count the charged packets in this q-family; sum c_q<=X. Pick a prime r dividing b+1 with r!=q if possible, and let j0=0. Otherwise all prime divisors of b+1 equal q, hence q<=b+1; pick any prime r dividing b*q+1 and set j0=1. Then r!=q, r|b*q^j0+1, j0<=1, and r-1<=b(b+1). By Fermat's little theorem, for every k>=1,

    r | b*q^(j0+k(r-1)) + 1.

This number is strictly greater than r, hence composite. At the indicated step d=b*q^j>=3, M1 makes the packet charged. If m_q>j0+(c_q+1)(r-1), all the first c_q+1 such indices are in [0,m_q-1], a contradiction. Therefore

    m_q <= j0+(c_q+1)(r-1) <= 1+(c_q+1)b(b+1).

Summing gives the explicit global bound for any solution

    Omega(u) <= omega(u)+b(b+1)(X+omega(u))
             <= X+1+b(b+1)(2X+1).                            (2)

In particular for any fixed X<=K, t<=T, and all odd prime factors of a at most L>=3, putting B=2^T, (2) yields

    a <= B * L^(K+1+B(B+1)(2K+1)).                            (3)

For fixed e<=E, use X<=e to replace K by E. For bounded X and bounded t, the number of prime factors of the odd part (including multiplicity) is now bounded even if the prime factors themselves grow. Thus any divergent-a family with bounded X has, after subselection, either t->infinity or largest odd prime factor ->infinity. This does not exclude those two possibilities. Bounds are on factor complexity, not on the number of ordinary primes in the forest.

## 7. M6: distinct exact solutions at fixed e cannot freely nest

For a fixed e the five-source closure, hence V,Y and X, is uniquely determined by the exact balance (unique supply, and the transfer identity; 5^X=2^(Y+1)/(V*(1+5^-e))). If two actual solutions have exponents a<a' with a'/a odd, then all binary source roots of the smaller solution still occur in the larger one; their descendant closures are unchanged and disjoint from the roots in Q=(2^a'+1)/(2^a+1). Subtract the two X-budgets. The new packet has charge zero including any source valuation at 5. For a>=2 the argument of M1 uses only an odd integer multiplier q>=3 (not primality), so 2^(a+1)-1 must be a new Mersenne leaf. In particular a odd >=3 is impossible. If a' = 3a and a>=3 then M3 excludes the pair altogether. This is a restriction on pairs, not an exclusion of all sequences: divisibility-antichains may be infinite.

## 8. Verification, remaining obstruction, and source notes

RUN.sh replays the exact arithmetic audit and checks hashes. The audit checks polynomial quotient identities, the binary magnitude and leaf-gap inequalities, the initial-run bit patterns, modular powers and periodicity, and finite actual known unitary-perfect balances. It also factors small source quotients by exact trial division and checks their complete local forests; these local controls do not imply genuine H2 solutions. It verifies the separate positive pure packet 13->7. The mathematical arguments in Sections 1–7, not the finite controls, establish the general implications. `BinaryPacketArithmetic.lean` is a standalone candidate for elementary gap, count, and finite modular sublemmas, NOT a formalization of all forest arguments; no Lean executable is available, so zero new kernel-accepted declarations, no new axiom audit. No `sorry` or custom axioms are intended. See verification.json for counts.

The previous fixed-X implication to bounded e, from `erdos1052_source_curve_20261203/README.md` §3, was replayed only at the level of its original arithmetic controls. Its mathematical proof remains an input. The earlier 2026-11-29 infinite-limit report provides the unique-parent/Graham path technique; the present M1 proof specializes it to exact binary quotient packets. Reference for the prime-chain method: S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, cited in the stored report. Original problem: https://www.erdosproblems.com/1052. Original target page: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. No new outside theorem beyond elementary cyclotomic factorization and Fermat's little theorem is needed.

O: no bound on X, t, or largest odd prime factor of a, and no proof all fixed-X solutions have bounded t or bounded largest odd prime factor. The original H2 remains open. In particular (2) alone does NOT imply (3) with a fixed L for all solutions. The next priority is the bounded-factor-count but large-prime branch, and the high dyadic branch, not increasing a finite exponent cutoff.
