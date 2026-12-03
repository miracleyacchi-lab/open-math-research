# Odd-e leaf-order peeling: effective multiplicity bounds without Yu

2026-12-03 JST. M = mathematical deduction using published Matveev theorem; C = exact arithmetic regression; O = open. **Original H2 remains open.** Target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Starting shared ledger blob `701c5f4f81fdd6d64606b1e0394229e7a2f76fc6`; LEDGER_SOURCE.txt blob `2af18641bc79b67323f67bc34727402349b5560e`, recorded source `415f59307cc1fdff4b94a752a5bb85cc0a4c4b44`; VERIFICATION.md blob `bcec3ec0a1c0ed584594f683baf2ca583a594cfb`. Previous two-place report retrieved at blob `3d80694069c177a0953ae0af9cf8ed20ccf243ef`; six local manifest entries checked. No new claim of historical priority or official proof. This report improves the previous odd-e fixed-prime multiplicity theorem and obtains a small-order restriction for arbitrary prime magnitudes; it does NOT prove that the admissible prime alphabet is finite.

## 1. Setting

Assume positive a,e and ordinary distinct primes P excluding 2,5 satisfy

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1)5^e prod_{p in P}p. (E)

Use odd e>1, gcd(e,15)=1 (original H2 satisfies this). Inherit the disjoint complete source forests from unique ordinary prime supply and F(P)=prod(1+1/p)<2. Since 3 is supplied by 5^e+1, no ordinary parent supplies 3; every p other than 3 is 1 mod6. Write p+1=2^h 5^w J_p, J_p the product of immediate ordinary children. M5 is the product of J_p over nonbase true roots of D5, not all descendant labels. All child products for distinct roots have disjoint prime factors, and each nontrivial product contains a prime 1 mod6 >=7.

For any K>=1 with M5<=K define l(x)=bitlength(x)=floor(log2 x)+1 and

    r=r(K)=max{r>=0: prod_{i=1}^r (6i+1)<=K}, c=r+1, L=3+l(K).

The empty product is 1. The number of nonleaf roots in any nonbase packet, and across all nonbase packets combined, is at most r: choose one distinct ordinary child at each nonleaf root and order these children. Their ith label is at least 6i+1. The same theorem works with local K bounding the selected packet's child product alone, and the actual number of its nonleaf roots in place of r.

## 2. M1 — a leaf-order dichotomy for every prime-power layer

Let q^m|e with q odd prime !=3,5 and m>=1, d=q^m, d0=d/q. The packet Q=(5^d+1)/(5^d0+1) is an odd, five-free integer >1. Since d divides odd e, its roots belong to D5. All ordinary primes p dividing Q have exact order 2d for 5, and each occurs once: if ord_p(5)=2f with f a proper divisor of d, p would divide both Q and 5^d0+1, violating squarefree ordinary supply. Hence p>=2d+1 and d divides (p-1)/2. Let s count roots, H=sum h, W=sum w, J=prod J_p<=K, F_r=prod_{p|Q}(1+1/p). Then

    2^H5^W J = Q F_r, 1<F_r<2, s<d, H,W<4d.

Indeed s>=d would give Q>5^d+1 by the root lower bound; the identity gives 2^H5^W J<2(5^d+1)<2^(4d). These bounds require no limit on root count or root magnitude.

For m=1 put gamma=6, n=d, D=d (Q=(5^d+1)/6). For m>=2 put gamma=1, n=d-d0, D=d0. Then

    rho=gamma Q/5^n, V=gamma 2^H 5^(W-n) J=rho F_r,
    0<rho<=6/5, 0<|rho-1|<=5^(-D).

Using gamma=6 for the first layer is essential: the denominator 5+1 is fixed, not an exponentially vanishing correction. Order the root labels p_1<...<p_s. Put f_j=prod_{i<=j}(1+1/p_i), S_j=L+sum_{i<=j} l(p_i). Define Lambda_j=V/f_j-1. For j<s its multiplicative term V/f_j has strictly positive 2-adic valuation H-sum_{i<=j}h_i+v2(gamma), so it cannot equal 1. For j=s, Lambda_s=rho-1 is nonzero. The rational third base gamma J/f_j has logarithmic height and absolute logarithm at most S_j, since its unreduced numerator and denominator are bounded by gamma J prod_{i<=j}(p_i+1). The exponents in the representation with bases 2,5,gamma J/f_j have magnitudes <=4d.

Apply the real-field multiplicative version of Matveev's theorem (Theorem 1, DOI 10.1007/s11139-025-01306-0; also Theorem 2.1, DOI 10.1016/j.jnt.2020.05.005). For rational bases, field degree 1, at most three logarithms, A_1=1, A_2=2, A_3=S_j, the numerical constant excluding S_j and (1+ln(4d)) is <=1.4*30^6*3^5*2=496011600000<10^12. Omit bases equal to 1 or zero exponents if necessary. Thus

    ln|Lambda_j| > -10^12 S_j(1+ln(4d)).                         (1)

These are published transcendence inputs, not verified by finite tests or newly proved here.

For j<s the exact tail G_j=F_r/f_j satisfies G_j-1<=2 sum_{i>j} 1/(p_i+1), from 1-prod(1-x)<=sum x and G_j<2. Hence

    |Lambda_j| <= rho*(G_j-1)+|rho-1|
               <=3((s-j)/(p_{j+1}+1)+5^(-D))
               <=3(d+1) exp(-min(ln p_{j+1},D ln5)).

For j=s use |Lambda_s|<=5^(-D). Combining with (1), using ln2>1/2 and 1+ln(4d)<=3+l(d), gives

    min(D,l(p_{j+1})) < A S_j (j<s),       D < A S_s (j=s),     (2)
    A=2^43(1+l(d)).

For the first inequality, min(D,l(p))<2 min(D ln5,ln p)+1 and ln(3(d+1))<=3+l(d). The resulting coefficient is bounded by A for every integer l(d)>=1 and S_j>=1. In detail 2*10^12*(l+3)+2*(l+3)+1 < 2^43*(1+l). Write U=2^44(1+l(d)) so A+1<=U. Put

    P_K(d)=L U^(r+1).

If D>=P_K(d), successively apply (2) while encountering only nonleaf roots. Starting at S_0=L, after j<=r such steps S_j<=L U^j; thus D>=P_K(d)>A S_j and l(p_{j+1})<A S_j<P_K(d) at the next root. If all roots were exhausted before a leaf, (2) at j=s<=r would contradict D>=P_K(d). Since there are at most r nonleaf roots, a leaf occurs within the first r+1 positions, and its bitlength is <P_K(d).

For a leaf p with w=0, J_p=1 and p=2^h-1>1, so 2^(h-1)=1 mod d with h-1>=1. Consequently ord_d(2)<=h-1<l(p)+1. More precisely l(p)=h so ord_d(2)<l(p). For a leaf w>0, p=-1 mod5 implies 5 is a quadratic residue modulo p by reciprocity. If h>=2 then p=3 mod4, and the order would divide the odd integer (p-1)/2, impossible. Thus h=1 and p=2*5^w-1, ord_d(5)<=w<l(p). Therefore the dichotomy is

    D<P_K(d) OR some leaf in Q has ord_d(beta)<P_K(d), beta=2 or 5. (3)

No hypothesis on number of leaf roots, root valuation differences, or mixed-root product congruence. Notice the distinction between D=q for the first layer and D=q^(m-1) for higher layers.

## 3. M2 — explicit multiplicity cap, without Yu

For beta=2,5 and q odd !=5, let t_beta=ord_q(beta) and u_beta=v_q(beta^(q-1)-1)=v_q(beta^t_beta-1)>=1. By elementary lifting of multiplicative orders,

    ord_{q^m}(beta)=t_beta q^max(0,m-u_beta).

This follows from LTE: for a unit x=1 mod q, v_q(x^k-1)=v_q(x-1)+v_q(k), and q does not divide (q-1)/t_beta. Put u_q=max(u_2,u_5). In (3), if the first alternative holds then q^max(0,m-u_q)<=D for m>=2 and equals 1 for m=1. In the leaf alternative it is <=the indicated order. Thus in ALL cases

    q^max(0,m-u_q) < P_K(q^m).                                  (4)

Since l(q^m)<=m l(q), define

    B_q=L [2^44(1+l(q))(u_q+1)]^c,  g=l(q)-1,
    S=max(16,ceil(4c^2/g^2),ceil(2 l(B_q)/g)).

Then the explicit integer strict upper bound is

    m < u_q + S.                                                 (5)

Proof: if m<=u_q, trivial. Otherwise x=m-u_q>=1 and m<= (u_q+1)x, so (4) gives q^x<B_q x^c. If x>=S, then log2 x<=sqrt(x) (x>=16), c sqrt(x)<=g x/2, and log2 B_q<l(B_q)<=g x/2. Hence B_q x^c<2^(g x)<=q^x, contradiction. The expression (5) can be computed exactly using integers, including u_q, and is drastically smaller than the earlier two-place Yu bound. Uniform coarse alternative u_q<=q-1 for q>=7, since beta^(q-1)-1<q^(q-1). No non-Wieferich assumption. This improves fixed-prime multiplicity, not the magnitude of q unconditionally.

Example q=43: u_q=1. K=1 gives m<21; K=50000 gives m<99; K=10^12 gives m<176. Prior two-place R(q,K,0) respectively 531480000000000000, 3343680000000000000, 7946400000000000000. The examples are parameter comparisons, not actual H2 solutions. For a finite allowed prime alphabet and K fixed, (5) gives e<=prod q^(u_q+S_q-1), now without Yu.

## 4. M3 — magnitude restriction for every prime divisor of e

At the first layer m=1, D=q, so (3) proves

    min(ord_q(2),ord_q(5)) < P_K(q).                             (6)

If the packet has no leaf roots, q<P_K(q) directly. If 4 divides ord_q(2), no pure leaf is possible: a prime Mersenne label 2^h-1 with exact 5-order 2q has h odd and h=3 mod4 (if h=1 mod4, p=1 mod5, 5 is a square and its order at p=3 mod4 is odd). Then ord_q(2) would divide h-1, a contradiction. In that case (6) holds with ord_q(5) alone. If mixed leaves are excluded by an independent argument, use ord_q(2) alone. These are necessary restrictions, not sufficient conditions for a solution.

### Effective cap on primes with sufficiently large orders
For fixed rational theta in (0,1], suppose both orders are >=q^theta (or every possible leaf type has this property). Put B=L*2^(45c) and

    E=max(16,ceil(16 c^2/theta^2),ceil(4 l(B)/theta)).

Then q<2^E. Indeed (6) gives q^theta<P_K(q)<=B*l(q)^c. If l=l(q)>=E, theta(l-1)>=theta l/2, whereas log2 B+c log2 l<theta l/4+theta l/4, impossible. This is an effective all-size exclusion for that order class, not a claim that all primes have high order. No finite exponent cutoff is used.

### Sparse candidate prime alphabet
For any Q0>=7 and fixed K, put A0=P_K(Q0). Every candidate q<=Q0 from (6) divides the integer

    G=prod_{i=1}^A0 (2^i-1)(5^i-1).

Since G<2^(2 A0(A0+1)), its number of distinct prime divisors is <2 A0(A0+1). Thus the number of possible prime divisors q<=Q0 across all odd-e solutions with M5<=K is O_K((log Q0)^(2c)), with an explicit (very large) constant. This is a sparsity theorem and does not prove finite cardinality. Within any single solution, at most r(K) first-layer packets can have nonleaf roots, because their child products are disjoint; every other q satisfies (6) with local K=1 and P_1(q)=4*2^44*(1+l(q)).

## 5. Verification and scope

`audit.py` and `verify.py` execute exact integer/Fraction arithmetic. Primary: 3600 multiplicative-order lifting controls (q primes<=2000, beta2/5,m<=6); 2400 strict-bound endpoint comparisons; 8 root-count controls; 4096 coefficient checks; six complete small source packet factorizations (d=7,11,13,17,19,49), 15 root and 21 prefix controls; 119 order-product divisibilities. All displayed factors are proved prime by deterministic trial division; the small packets are not asserted to satisfy full E. In fact these examples have no leaf roots, so they do not test the existence of a leaf in a true H2 solution. Independent direct orbit enumeration gives 72 small lifting controls; 9 parameter examples, all six packets and 21 prefixes, 15 high-order cap endpoint checks, 3 eligible Mersenne parity examples. Reproduction compares exact JSON. Finite controls verify the integer calculations, not Matveev or general coverage by extrapolation. Matveev theorem checked in publisher HTML, rather than relying on inaccessible PDF screenshots. Source: https://doi.org/10.1007/s11139-025-01306-0, Theorem 1; https://doi.org/10.1016/j.jnt.2020.05.005, Theorem 2.1.

Previous results even-e e<M5 and binary elementary caps are not new here. No new exclusions of X33,39,45,51. No Lean/lake installed locally; no Lean kernel acceptance, axiom audit, official H2 submission or assignment changes. Mathematical result is M, arithmetic controls C, not official proof. Still open: absolute M5,M2,X,a,e, or bounded K plus arbitrary low-order prime alphabet. In particular neither a polynomial-logarithmic count of candidate primes nor bounds on each multiplicity prove that their union is finite. Next use actual source equations and disjoint leaf-root constraints to attack the low-order prime classes, rather than treat sparseness as an absolute bound.
