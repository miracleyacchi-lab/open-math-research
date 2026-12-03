# Erdős 1052 — pure-forest gap and explicit bounds on exponent multiplicities

2026-12-02 JST. M = paper proof; C = executed exact arithmetic; P = uncompiled candidate; O = open. The original H2 and assigned problem ID are unchanged. These results do not prove a uniform absolute bound on a.

## 1. Scope and sources

Assume positive integers a,e and distinct primes P other than 2,5 satisfying the exact balance

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p.       (E)

Use the already-established complete disjoint source forests D2,D5. For a vertex p, h_p=v2(p+1)>=1, t_p=v5(p+1)>=0, and p+1=2^h_p 5^t_p prod_children q. The ordinary-prime supply is unique: each ordinary prime occurs at most once in the complete left-hand factorization, so ordinary descendants from distinct source factors are disjoint. Put X=v5(2^a+1)+sum_D2 t_p; X<=e, F(D2)<2, where F(S)=prod_S(1+1/p). The prime 3, when a source root, cannot be supplied again. Write a=b u, b=2^v2(a), u odd. Omega is the number of prime factors with multiplicity, omega counts distinct prime factors, tau is the divisor count, and Pplus(u) is the largest prime factor (Pplus(1)=1).

The start shared ledger blob was 8263f4208dbd1f68ccf78e36f5e15020323e6096; index dd251686472f75758010a72fb4cc1a36868579e4. Integrated exact target and verification were retrieved at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 (blobs b4cacd7f1dd8fc29de375938c713eb77fdb3a623, ee24362a12ed5cbbbe79c43cde056f109b5d0f9b). Previous binary_representative_cap_20261202 publication README was read back at blob 0d2c5315da9dd5c906095e866284c52ec2aaeae3; its local SHA256SUMS and bash RUN.sh were checked again successfully. Earlier odd-e forced leaf and packet budget arguments are in packet_leaf_20261201, twin_mersenne_packets_20261201, paired_packet_growth_20261201 and leaf_packing_20261201. The latter already gives stronger asymptotic multiplicity constraints in some odd-e families; the present contribution is a pure-forest gap, explicit odd-a all-divisor bound, and uniform multiplicity control for every fixed binary layer b, including even e and the previously special q=3 case. No claim of historical priority or additional kernel-checked declarations.

## 2. M: pure ordinary-prime forest without 3 has F<4/3

This lemma requires only a finite complete forest of distinct ordinary primes (not 2,3,5), unique parent, and t_p=0 at every vertex. It does not require the full balance (E). All its primes are 1 mod3 by child closure (a prime 2 mod3 would have child 3). Thus all h_p are odd, from p+1=2^h_p prod_children q mod3. All leaves are Mersenne primes 2^h-1; h is odd >=3, and distinct leaves have distinct exponents. Apart from 7,31,127 the leaf exponents are >=13, because 511=7*73 and 2047=23*89 are composite.

Choose one child at each internal vertex to partition the forest into upward paths starting at leaves. At any upward step p->q we have q>=2p-1. By backward induction the product along a path starting at p is <=(p+1)/(p-1), since (q+1)/(q-1)<=p/(p-1). The product strictly above p is therefore <=p/(p-1). A forced unary parent is always on its child's path.

When p=3 mod5, a pure unary parent q=2^h p-1 must have h=3 mod4 (the other odd class yields a multiple of 5); hence q>=8p-1 and q=3 mod5. The entire tail above p is bounded by A(p)=1+1/[7(p-1)]. For a unary step, induction and monotonicity of (1+1/q)A(q) give the claim using q=8p-1. Indeed

    A(p) - (1+1/(8p-1))*A(8p-1)
       = 3(9p-2)/[7(p-1)(4p-1)(8p-1)] > 0.

If the next step is branching, q>=14p-1 (another child >=7), so the unrestricted entire path from q is <=14p/(14p-2)<A(p). An empty tail is also covered. This is a finite induction, not a claim about existence of infinite prime paths.

Path from leaf 7:
- If 13 absent, next unary h=1 is excluded 13, h=3 is composite 55, all remaining unary h>=5. Branching requires another child >=19 since 7 and 13 unavailable. Thus next label >=223 if present. Product <=(8/7)*(224/222)=128/111.
- If 13 present, it is the unary parent of 7. If 103 absent, next unary h=1,3,5 gives 25,103,415 (excluded or composite); h>=7 gives >=1663. Branching has another child >=19, so next label >=493. Product <=(16/13)*(494/492)=152/123.
- If 103 present, it is the unary parent of 13. Its residue is 3 mod5. Product <=(128/103)*A(103)=45760/36771. This exceeds the preceding two safe bounds. It bounds the entire 7 path even if the next steps are absent.

Path from leaf 31:
- If 61 absent, first unary h=1 gives 61, h=3 gives composite 247, h>=5 gives >=991. A branch with another child >=7 gives >=433. Product <=(32/31)*(434/432)=28/27.
- If 61 present, it is the unary parent of 31. If 487 absent, next unary h=1 gives composite 121, h=3 gives 487, h>=5 gives >=1951. Branching gives >=853. Product <=(32/31)*(62/61)*(854/852)=224/213.
- If 487 present, it is the unary parent of 61. Product <=(32/31)*(62/61)*(488/487)*(487/486)=256/243. This exceeds both preceding bounds.

The path from leaf 127 contributes <=64/63. The product over all higher leaves is at most

    prod_(h odd >=13) (1-2^(1-h))^(-1) <= 1/(1-1/3072)=3072/3071,

by the finite product inequality prod(1-z)>=1-sum z and the geometric series. Missing leaves may be overcounted by their upper factors >=1. Consequently the following uniform bound holds for *every* such forest, regardless of the number and size of vertices:

    F <= U0=(45760/36771)*(256/243)*(64/63)*(3072/3071)
          = 767725404160/576249850323 < 4/3.                 (P)

This is not just an enumeration of small forests. The strict gap 4/3-U0=607729604/576249850323 is exact.

## 3. M: cyclotomic packet envelope

For each d|u set Q_d=Phi_(2bd)(2) (because b is a power of 2), so prod_d Q_d=2^a+1. Let S_d be the complete descendant forest of its ordinary roots, H_d=sum h, W_d=v5(Q_d)+sum t. Cancellation gives

    F_d=F(S_d)=2^H_d 5^W_d/Q_d,  sum W_d=X,  prod F_d=F(D2)<2.

For c=d/rad(d), x=2^(bc), epsilon=mu(rad(d)), the normalized R_d=Q_d/2^(b phi(d)) is exactly the Mobius product

    R_d=prod_(j|rad(d)) (1+x^(-j))^mu(rad(d)/j).

All j are odd. The j=1 factor is (1+1/x)^epsilon, and the sum of all other increments is at most S=1/[x(x^2-1)]<1/x^2. Finite product inequalities (1+z)^(-1)>=1-z, prod(1-z)>=1-sum z, give

    (1+1/x)^epsilon (1-S) <= R_d <= (1+1/x)^epsilon/(1-S).

It follows that 1-1/x<R_d<x/(x-1), and R_d>1 iff epsilon=1. If epsilon=1 and d>1, let r be the least prime dividing d and z=x^-r. The factor at j=r is inverse, and all other possible positive indices besides j=1 have j>=r+2. Their increment sum is <=z/(x^2-1)<=z/3. Thus R_d/(1+1/x)<=[(1+z)(1-z/3)]^(-1)<1. For d=1, R_d=1+1/x.

If W_d=0, F_d=2^(H_d-b phi(d))/R_d>=1 and <2. Therefore F_d=1/R_d for negative sign, and F_d=2/R_d for positive sign. Such a packet is pure. A positive pure packet has F_d>=2/(1+1/x)>=4/3, so (P) shows it must contain 3. There is at most one such packet in the binary forest; if 3 is absent, there are none.

## 4. M: all nontrivial packets cost at least one if a is odd

Assume b=1. The prime 3 is a root of Q_1=3. If 3 divides a, 9 divides 2^a+1 by 2^3=-1 mod9, impossible. If 5 divides a, 11 divides 2^a+1 because 2^5+1=33, and 11+1 supplies 3 again. Hence every prime factor of a is >=7. Every packet d>1 excludes 3, by disjoint supply. A positive-sign packet with W=0 is impossible by Section 3.

For a negative squarefree d>1, c=1, x=2 and all j>1 in the product are >=7. Sum of their increments <=1/96, so pure W=0 would imply F_d=1/R_d >=(3/2)*(95/96)=95/64>4/3, impossible by (P).

For a negative nonsquarefree d>1, c>=7 is odd, x=2^c. If W=0, F_d=1/R_d<x/(x-1). Each pure leaf h must satisfy h>c (otherwise its factor alone >=x/(x-1)). Since h is odd, h>=c+2. The path bound gives F_d<=1/(1-2/(3x)), summing 2^(1-h) over these distinct odd h. However

    (1+1/x)(1-S)(1-2/(3x)) > 1  (x>=8).

Proof: (1+1/x)(1-2/(3x))=1+(x-2)/(3x^2)>=1+1/(4x) when x>=8, and the loss from (1-S) is <=(1+1/x)S<=9/(8*63*x)<1/(4x). The normalized lower bound on F_d contradicts the path bound. Thus W_d>=1 for all d>1.

Summing the disjoint packet costs gives the all-divisor bound

    tau(a)-1 <= X, Omega(a)<=tau(a)-1<=X.                (A)

In particular a<=Pplus(a)^X<=Pplus(a)^e. This controls the multiplicity of *every* prime factor simultaneously, not the size of the largest prime factor. It requires no bound on the number of leaves or multiplier representatives.

## 5. M: even b, prime-power packets force a prime exponent

Assume b>=2. For an odd prime q|u and j<=v_q(u), put M=b q^(j-1), x=2^M. The packet d=q^j has

    Q=(x^q+1)/(x+1),  R=(1+x^-q)/(1+x^-1).

If its cost W=0, then F=(1+1/x)/(1+1/x^q), with 1<F<1+1/x. Each leaf has h>M and cannot have even h (the only prime 2^h-1 with even h is 3). If the Mersenne prime 2^(M+1)-1 is absent as a leaf, all h>=M+3, odd. The path bound then gives F<=1/(1-1/(3x)). But

    (1+1/x)(1-1/(3x))-(1+1/x^3)
       = (2x-3)(x+1)/(3x^3)>0.

Since q>=3 this contradicts the exact F. Thus W=0 forces the leaf 2^(M+1)-1, and consequently M+1 must itself be prime (a composite exponent factors a Mersenne number). This generalizes the earlier prime-power obstruction without requiring odd e.

Choose r to be the least prime factor of b+1, and ell the least prime factor of br+1. Both are odd; ell!=r. Define D_b=max(r-1,ell-1)<=b(b+1). For q!=r, all j=1+k(r-1) with k>=1 have M+1 divisible by r and strictly larger than r, using Fermat's theorem. Hence such packets cost >=1. For q=r use j=2+k(ell-1), k>=1, and the divisor ell of br+1, giving the same conclusion. Let E_q count these indices <=m_q=v_q(u). Then

    m_q <= (r-1)(E_q+1)                 if q!=r,
    m_q <= (ell-1)(E_q+1)+1           if q=r.

For k=omega(u)>=1 there are 2^(k-1) squarefree even-subset (positive-sign) indices, including d=1. By Section 3 at most one has cost zero, and these indices are disjoint from all selected prime-power indices j>=2. So X>=sum E_q+2^(k-1)-1. Since k<=2^(k-1),

    Omega(u)<=D_b(sum E_q+k)+1 <= D_b(X+1)+1.            (B)
    a<=b Pplus(u)^[D_b(X+1)+1].

If u=1 the bound simply holds with a=b. This proves explicit boundedness for fixed X, b, and an upper bound on the largest odd prime factor of a, for either parity of e. It does not bound b or Pplus(u) independently.

## 6. M: improve (B) for the odd-e branch

Use the established parity theorem: if e is odd, a=2s with s odd, and 3 is a source root of D5. Thus b=2, r=3; all binary packets exclude 3. If 9|s, then 2^18+1 divides 2^(2s)+1, so 109 (prime) is a source root; 11|109+1 and 3|11+1, giving a forbidden second supply of 3. Hence v_3(s)<=1 (this particular exclusion is prior work; rechecked exactly here).

For every other prime q|s, take the period d_q=ord_3(q) in {1,2}. The indices j=1+kd_q, k>=1, force positive costs as above. Let E=sum E_q, k=omega(s), c=1_(3|s). Then Omega(s)<=2E+2k-c. All 2^(k-1) positive-sign squarefree packets consume >=1 because none contains 3; disjointness gives X>=E+2^(k-1) when k>=1. Consequently

    Omega(s)<=2X-2^k+2k-c <= 2X.                       (C)
    a=2s<=2 Pplus(s)^(2X)<=2 Pplus(s)^(2e).

For s=1 the same last inequalities hold by the empty factorization convention. This proves that in a hypothetical unbounded sequence with odd e and bounded X, Pplus(a/2) necessarily tends to infinity along any subsequence where a tends to infinity. The bounds on Omega and tau alone cannot exclude prime or squarefree exponents with arbitrarily large prime factors. The earlier upper bound conditional on X+B remains a different sufficient condition.

## 7. C: actual verification and limitations

Run `python audit.py > result.json; python verify.py result.json > verification.json`. Both were executed. The audit uses exact Fraction arithmetic and triangular integer factorization versus Mobius products for 1,005 normalized packets, 360 even-layer prime-power gaps, 106 odd-a packet cases, 35 exactly trial-factored small prime-power quotients (9 valid local ordinary supply forests, 4 pure with F<2), 5 source-only transfer-compatible controls and 3 exact known balances outside H2. Period certificates 4,960; 5,000 general even-layer budget controls and 10,000 odd-e controls. The independent verifier uses an SPF sieve, independent signed subsets, Fermat periods rather than minimal periods, 9,997 gap regressions, 3,120 periodic certificates and 78,000 multiplicity tests. Pure forest validation covers 17,981 candidate prime roots below 200,000, 59 valid pure trees, all 64 disjoint unions of the eligible roots <=1000, and 5,000 additional disjoint union regressions. The largest ratio in that small exact enumeration is 67108864/50901727, not a claimed global maximum. No finite forest control is inferred to extend to H2. The mathematical inequalities and proof above carry the unbounded quantifiers; finite controls test identities, implementation and boundary cases.

No Lean/lake executable in this runtime. The arithmetic candidate contains only elementary rational statements, not the full forest theorem. No new kernel acceptance/axiom audit or increment to existing counts. Official target/lease/assignment not changed; no beat/note/submission. Original H2 and both R2 children remain open. A uniform X bound is still missing; even if it were obtained, the remaining largest-prime-factor and unbounded binary-layer cases require new mathematics. In particular do not describe (A), (B), or (C) as an unconditional absolute bound on a.
