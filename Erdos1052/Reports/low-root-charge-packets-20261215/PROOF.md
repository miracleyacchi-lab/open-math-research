# Forced low-own-charge internal roots in five-source packets (2026-12-15 JST)

Paper-level elementary implications for actual single-five unitary perfect numbers. No absolute bound on a or unrestricted e, no Lean kernel/checker/official submission. New contribution: first nonzero 5-adic coefficient forces a low-own-charge root with a genuine child, not merely a large nonleaf-root mass or a generic first fork. Applies for all sizes and arbitrary depth, number of roots, and total transfers.

## 1. Setup and elementary structural facts

Let n=2^a 5^e prod_{p in P}p be an actual unitary perfect number, with a,e positive and P distinct odd primes outside 5:

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.

Ordinary primes in P have unique multiplicity-one suppliers. Edges from an ordinary vertex to ordinary factors of p+1 decrease in prime label. The complete forests of the two source numerators and of distinct multiplicative packets of a source are therefore disjoint.

Write e=b u with b=2^v2(e), u odd. For d|u,d>1, set

    R=rad(d), m=b*d/R,
    Q_d=Phi_(2d)(5^b)=Phi_(2R)(5^m).

The cyclotomic factorization 5^e+1=prod_{d|u}Q_d shows Q_d is odd for d>1 (v2 of both full numerator and base factor Q_1=5^b+1 is one). Q_d is >1 by the primitive-root product, and 5-free by its constant coefficient. Thus Q_d is a product of distinct ordinary true roots. For every such root p,

    ord_p(5)=2 b d.                                      (1)

Indeed its half-order divides bd with odd quotient. Write it b*c, c|d. If c<d, p would divide 5^(bc)+1, hence an earlier packet Q_delta, delta|c|u, in addition to Q_d. That contradicts ordinary-prime multiplicity-one supply. Thus p=1 mod 2bd.

Write p+1=2^h_p 5^w_p J_p, with J_p the product of ordinary children. A leaf means precisely J_p=1. If b>=2, (1) gives p=1 mod4, so every true root has h_p=1. A positively five-charged true root (w_p>0) has h_p=1 even when b=1: otherwise p=3 mod4, p=-1 mod5, so the quadratic reciprocity law gives (5/p)=1 and ord_p(5) odd, contrary to (1). Any charged leaf consequently has p=2*5^w-1, w positive and even (odd w gives a multiple of 3 bigger than 3).

For completeness, via Möbius inversion

    Phi_(2R)(Z)=prod_{s|R}(1+Z^s)^mu(R/s),

whose constant term is 1 and linear coefficient is mu(R) in {-1,+1}. In particular,

    Q_d = 1+mu(R)*5^m mod 5^(m+1),
    v5(Q_d-1)=m.                                        (2)

This is a congruence of integers, not a polynomial equality between the forest and the cyclotomic polynomial.

## 2. The low-own-charge internal-root theorem

Suppose Q_d has no zero-charge leaf among its true roots. This holds automatically for even e (b>=2), since h=1 and w=0,J=1 would give p=1.

Claim: some true root p is internal and w_p<=m.

Proof by contradiction. Suppose every true root with w_p<=m is a leaf. There can be no zero-charge root: such a root would be a leaf under this supposition, contrary to the hypothesis. Thus every root has w>=1 and h=1 as above. Let K be the number of true roots and w0 their minimum own charge. Modulo 5, each root is -1 and Q_d=1, so K is even. Consequently

    Q_d = prod_roots(1-2*5^w_p J_p).

If w0>m, this is 1 mod 5^(m+1), contradicting (2). Otherwise every root with w=w0 is a leaf by supposition; since the leaf label is 2*5^w0-1 and labels are distinct, there is exactly one such root. All other terms in the expanded product have valuation at least w0+1. Hence

    Q_d = 1-2*5^w0 mod 5^(w0+1).

If w0<m this contradicts v5(Q_d-1)=m. If w0=m it forces -2=mu(R) mod5, impossible. This proves the claim. No bound on the other own charges or the number of roots is assumed.

In fact when every root is charged, any minimum w0<m must have at least two roots of that own charge and sum_{w_p=w0}J_p=0 mod5. If w0=m, then -2 sum_{w_p=m}J_p=mu(R) mod5. In the latter case a UNIQUE minimum-charge root has J_p=2 or3 mod5, hence at least one ordinary child is a quadratic nonresidue modulo5. These supplementary constraints follow from the same first coefficient.

Generalization: for a single repeated odd prime beta>=5, and even exponent E=b*u, replace every 5 by beta. Every nonbase packet has h_root=1, no zero-charge leaf, and first beta-adic coefficient +/-1. The coefficient -2 differs from both +/-1 modulo beta. Thus the main assertion holds for every such beta, even with b arbitrarily large, under the exact corresponding unitary-perfect balance. No uniform statement for multiple repeated odd hubs is asserted.

## 3. Odd e: exact condition excluding pure true leaves

Assume b=1. If a zero-charge root is a leaf, p=2^h-1 prime, so h is prime. Since d>1 and p>=2d+1, p!=3 and h is odd. Now p=3 mod4 and ord_p(5)=2d is even, hence (5/p)=-1. Quadratic reciprocity and p=2^h-1 imply h=3 mod4: the only possible odd-h residues modulo5 are p=1 or2, and a nonresidue must be 2. Also d|p-1 implies

    d | 2^(h-1)-1, ord_d(2) | (h-1).

Since v2(h-1)=1, a pure leaf is impossible if 4|ord_d(2). The theorem of section 2 therefore holds for every odd-e packet with this condition. In particular it holds whenever d contains a prime q with 4|ord_q(2); the order modulo q divides the order modulo d. It uses no generic density or GRH.

For odd e, the excluded-pure-leaf condition is not asserted for all d. A zero-charge internal root can have h>1. The conclusion remains w<=m, but h need not be 1.

Mod-3 sharpening in actual E: the ordinary prime 3 has only one supplier. In any five-source packet whose complete forest does not contain 3, every label is 1 mod3 (a label 2 mod3 would supply 3). Therefore its rows have h+w odd. For even e every true root has h=1, hence w is even in all but at most one packet; for a odd or 4|a, 3 is owned by the binary source (in the latter case by its Fermat base: 2^b_a+1=2 mod3, where b_a=2^v2(a)>=4, is 5-free, so an ordinary prime factor 2 mod3 supplies 3), so all five packets are 3-free. In even-e squarefree packets this sharpens w<=2 to w in {0,2} and w<=4 to w in {0,2,4}, respectively, whenever the respective b is 2 or4 and the packet is 3-free. If all roots are charged, b=2 forces minimum w=2 and the coefficient sum condition of section 2; b=4 permits minimum w=2 only if repeated with sum J=0 mod5.

For odd e, 3 is in the base Q_1=6, so EVERY nonbase packet is 3-free. Any positive-charge true root has h=1 and hence even w. In particular for squarefree d with 4|ord_d(2), w<=m=1 now forces **w=0** at the forced internal root. This is stronger than merely requiring a nonleaf: in odd-prime e=q with 4|ord_q(2), one of the true roots of the sole nonbase packet must have own five-charge exactly zero and at least one ordinary child. Its whole descendant tree need not be charge-free.


## 4. Disjoint local descendant cost; explicit exponent bound under a local cap

For the forced internal root p of section 2, let D_p be its forest of PROPER descendants and define

    C_p=H(D_p) log_5 2 + W(D_p),
    H(D_p)=sum_{v in D_p} v2(v+1),
    W(D_p)=sum_{v in D_p} v5(v+1).

Its child product J_p>1 telescopes as

    J_p prod_{v in D_p}(1+1/v)=2^H(D_p) 5^W(D_p),

so log_5 J_p<C_p. From (1) and the row identity,

    bd+1 <= 2^(h_p-1) 5^w_p J_p
          < 5^(m + C_p + (h_p-1)log_5 2).

Consequently

    C_p + (h_p-1)log_5 2 > log_5(bd+1)-m.           (3)

For even e, h_p=1, so (3) is a bound on PROPER descendants alone. For squarefree d, m=b. In particular for e=bq with q an arbitrary odd prime, b in {2,4}, there is a true root p with own charge <=b and

    C_p > log_5(e+1)-b.                            (4)

Thus a uniform local bound C_p<=M on one such forced root would imply e+1<5^(M+b)<=5^(M+4), independently of every other source, depth or other packet. This is an explicit conditional exponent upper bound, NOT an unconditional bound on e or a. Even a bounded e would still leave the fixed-e binary escape.

The H2 condition 8 not dividing e gives b<=4. For every squarefree nonbase d|u, the forced root w<=4, and there are at least 2^omega(u)-1 such distinct internal roots if e is even. For all nonbase d the bound w<=b*d/rad(d) applies.

Define H_N,W_N as total dyadic/five mass of the ordinary nonroot vertices of the five-source forest. The forced proper descendant forests for different packets are disjoint. Let r=omega(u). For even e, r>=1, we obtain

    H_N log_5 2 + W_N
       > sum_{squarefree d|u, d>1} max(0, log_5(bd+1)-b)
       > 2^(r-1) log_5 rad(u) + (2^r-1)(log_5 b-b).    (5)

The strict first inequality also holds when some terms vanish, since the forced descendant costs are positive. The last follows by counting each prime in exactly 2^(r-1) squarefree divisors. If X is incoming five charge and Y=H(full five forest)=floor(X log_2 5), then X+W_N exceeds the left side of (5). This is a local allocation theorem; older global S estimates may be stronger numerically in other regimes.

For odd e let B be the set of prime factors q of u satisfying 4|ord_q(2), s=|B|. Every squarefree d containing a member of B qualifies, giving at least 2^r-2^(r-s) distinct internal roots with w=0 by the mod-3 sharpening. For arbitrary d the number containing a member of B is tau(u)-prod_{q notin B}(1+v_q(u)). The analogous sum of (3) uses C_p+(h_p-1)log_5 2; disjointness gives a total at most (Y-R5)log_5 2+W_N where R5 is the total number of five-source roots. No assertion is made that B exhausts all exponent primes.

### 4a. Allocation to the official internal-exception count, or to large zero-charge root descendants

Let K5 be the number of ordinary internal vertices in the five-source forest whose smooth multiplier 2^h 5^w is not 2, i.e. the five-side part of the official exception count. For even e each nonbase packet either has a true root with own w=0 (necessarily h=1 and internal), or all roots are paid; the low-charge theorem gives an internal paid root, an official exception. Thus among N=2^r-1 squarefree nonbase packets, at least max(0,N-K5) have a zero-charge true root with h=1. For each such packet choose that root. Its descendant cost satisfies C_p>log_5(bd+1), without subtracting b in (3).

For odd e, for each actual nonbase root ord_p(5)=2d implies (5/p)=-1 iff p=3 mod4, equivalently h>=2. In fact if p=1 mod4 the 2-adic valuation of its order is 1 strictly smaller than that of p-1, so 5 is a square; if p=3 mod4 it is a nonsquare. Quadratic reciprocity and Q_d=1 mod5 show that the product of these Legendre symbols is 1. Thus the number of roots with h>=2 is even. They are charge-free at the root and have odd h>=3 by the mod-3 rule. In each qualifying squarefree odd-e packet (4|ord_d(2)), no pure leaf is possible and there is a zero-own-charge internal root. Either a zero-own-charge h=1 internal root exists (cost C_p>log_5(d+1)), or the packet has at least TWO distinct h>=3 zero-own-charge internal roots, both official exceptions. Thus at least max(0,2^r-2^(r-s)-floor(K5/2)) qualifying squarefree odd-e packets contain a zero-charge h=1 root of the specified cost.

All costs chosen in distinct packets are disjoint. In either branch, if at least M of these packets have a qualifying zero-charge h=1 root, the sum of their log_5(bd+1) is strictly below H_N log_5 2+W_N (with b=1 in the odd branch). This gives a combined exception-count/descendant-cost tradeoff. For odd prime e=q with 4|ord_q(2), either K5>=2 or the single nonbase packet contains a zero-charge h=1 root with C_p>log_5(e+1). In particular the latter implies e+1<5^M0 if all such proper descendant costs are <=M0. This is still conditional, and w=0 describes the root, not its full tree. No upper bound for descendant costs or exception count is proved.


## 5. Odd prime-power packet: stronger necessary all-leaf conditions

Suppose b=1, d=q^j (q odd prime !=5, j>=1), and EVERY true root of Q_d is a leaf. We prove necessary conditions that do not assume a root count bound.

Let t=v2(q-1). Put x=5^(q^(j-1)); then Q_d=(x^q+1)/(x+1) and Q_d-1=x(x^(q-1)-1)/(x+1). Since v2(x-1)=2, v2(x+1)=1, elementary LTE gives v2(Q_d-1)=t+1. Thus Q_d=1 mod4 but not 1 mod2^(t+2).

Pure leaves have h=3 mod4 as in section 3. Since q|2^(h-1)-1 and q>=2^t+1, h-1>t. Hence every pure leaf is -1 mod2^(t+2). Their count A is even (Q_d=1 mod4, charged leaves=1 mod4). If all roots are pure their product is therefore 1 mod2^(t+2), impossible. If none is pure the coefficient argument of section 2 rules out all leaves. Thus A>=2 and there is at least one charged leaf.

For a charged leaf, p=2*5^w-1 with w even, v2(p-1)=3+v2(w), and ord_q(5)|w by (1). If all such leaves had v2(w)>=t-1, their product and the even number of pure leaves would make Q_d=1 mod2^(t+2), impossible. Therefore some charged leaf has 1<=v2(w)<=t-2. Together with section 3 (existence of a pure leaf),

    t>=3, v2(ord_q(2))<=1, v2(ord_q(5))<=t-2.      (6)

In particular every odd prime-power packet outside conditions (6) has a nonleaf true root. These are necessary, not sufficiency or an actual UPN witness. For q prime with q not 1 mod8, this gives an unconditional nonleaf-root assertion even if pure leaves would otherwise be permitted.

Additional 5-adic count: let k=v5(ord_d(2)), D=ord_d(5) (q!=5), and K=min(q^(j-1),k+1,D). A pure leaf has 5^k|(h-1) and h-1=2 mod4. Since ord_{5^(k+1)}(2)=4*5^k, it satisfies p=2^h-1=-3 mod5^(k+1). A charged leaf has D|w, hence p=-1 mod5^K. By (2), Q_d=1 mod5^K. If A,B are the numbers of pure and charged leaves, this gives (-3)^A(-1)^B=1 mod5^K, hence 3^(2A)=1 mod5^K. The elementary order ord_{5^K}(3)=4*5^(K-1) follows from ord_5(3)=4 and v5(3^4-1)=1 (LTE). Thus

    A >= 2*5^(K-1).                               (7)

Moreover all pure h are distinct and h-1 positive multiples of ord_d(2). Ordering them yields sum(h-1)>=ord_d(2)*A(A+1)/2. Since p=2^h-1>2^(h-1), and log_2 Q_d<phi(d)log_2 5+1 (normalized Möbius product has log absolute value <=1/4), this forces

    ord_d(2)*A(A+1)/2 < phi(d) log_2 5+1.          (8)

Equations (7)-(8) are additional explicit exclusions if the minimum required pure-leaf count is too large. For j>=2 and q!=5 we have K=k+1: v5(ord_{q^j}(2))=v5(ord_q(2)) since the kernel of reduction modulo q has q-power order; q>=5^k+1, hence q^(j-1)>=k+1 and D>=log_5(d+1)>k (since d|5^D-1), giving the claimed K. None of these conditions rules out all odd prime-power indices.

## 6. Source comparison / verification / limitations

Original https://www.erdosproblems.com/1052 open; assigned official exact H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 retrieved 2026-12-15. H2 asks for a uniformly bounded a and includes 8 not dividing e. Quadratic reciprocity: https://dlmf.nist.gov/27.9 . Prior internal reports compared: source-leaf-mod8-charge-20261209 (root order and reciprocity), forced-packet-paths-20261214 (first cyclotomic coefficient and unary forks), root-coefficient-mass-20261209 (global nonleaf-root mass), prime-index-root-mass-20261215 (order-based root mass/density), common-order-spacing-20261214 (global nonroot charge), superlinear-packet-budget-20261215 (global height budget). The first coefficient and root order are inherited; the low-own-charge allocation, odd leaf-only constraints and disjoint local descendant budget are the deductions here. Targeted comparison only, not an exhaustive novelty audit.

The new theorem is elementary and works for every size under its hypotheses. It does NOT give an unconditional upper bound on the required descendant costs C_p, on X, e, or a; no official H2/R2 child is closed. No numerical solution or actual new UPN is asserted.

Actual two complete Python runs matched byte for byte: 300 cyclotomic coefficient checks, 66,652 synthetic root profiles (1,898 matching the target first coefficient), 12 exact order checks, 2,130,775 synthetic odd-leaf congruence profiles (none matching these chosen small indices), 35 allocation controls, and a separate positive synthetic odd-profile control q=1609. Synthetic controls do not assume actual leaf primality, let alone a unitary perfect balance. SHA256 check.py d342516a7e99a8077c7274c3b57d0be6c817f9eb275b077911e9ff517ed10483; check.log 01d5b8f8c537d4e3d82edcd7c05741b27ed7738698e12e0a0b4b9eb2256f1e31.
