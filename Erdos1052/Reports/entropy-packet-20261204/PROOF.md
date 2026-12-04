# Refined packet compression: linear residual fractions at the square-root scale

2026-12-04 JST. Target unchanged: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. H2 OPEN. Starting ledger blob `4cce139af634e1c2498635fd4f5f8c42c04b72a7`, source pointer `2af18641bc79b67323f67bc34727402349b5560e`, VERIFICATION, RESEARCH_WORKFLOW, active imports and exact saved target `Erdos1052/Research/legacy/phase9/target_H2.txt` blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623` read. Prior circular-packet proof blob `0b61f9f197c2c041de66246a5fd3937a2669a80c`, lattice-norm MODULAR, support-antichain, recurrent-path, all-packet cut and adaptive-alphabet records compared. This is a targeted continuation, not an exhaustive reproof of the archives or a literature priority assertion. New result: the logarithmic overhead in the earlier circular-packet inequality can be replaced by a relative path-length/mark-count budget. This gives finite bounds even for a fixed positive linear fraction of a square-root-or-larger lattice scale. Five-source norm admits a stronger weighted bound without a size/logarithmic overhead. No favorable scale is claimed for every actual balance.

## 1. Exact setting

Use

    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p. (E)

Here a,e>0, P consists of distinct ordinary primes other than 2,5. By unique ordinary supply, each packet A dividing one source has its complete ordinary-descendant forest S with disjoint component trees. Let beta in {2,5}, gamma=7-beta, A=c prod_roots p, c=gamma^v_gamma(A). For p_v in S,

    p_v+1=beta^h_v gamma^w_v prod_child p_child,
    h_v,w_v>=0, h_v+w_v>=1, F(S)=prod_v(1+1/p_v)<2.

We use c<=25 for binary packets (prior exact source five-valuation cap K04) and c<=2 for five packets (5^e+1 has 2-valuation one). These are explicit hypotheses for the local inequalities below. Three packet types are used: full A=beta^n+1; proper odd quotient A=(beta^n+1)/(beta^d+1), n/d odd>=3; primitive A=Phi_(2n)(beta) with n=b d, b a power of two, d odd. In actual E the upper index n divides the corresponding exponent with odd cofactor; for a full source n equals that exponent. All forests are genuine complete packet forests, not arbitrary subsets. Exact cancellation gives beta^sum h gamma^sum w=(A/c)F(S); since A<=beta^n+1, sum h<=n+1. For a proper quotient the stronger sum h<=n-d follows from A<beta^(n-d).

Fix integer 2<=H<=n. Any representation h_v=j_v H+delta_v with j_v nonnegative integers, delta_v signed integers is permitted. Set

    D=sum |delta_v|, W=sum w_v, R=D+3W, B=R+1,
    E0=sum max(0,-delta_v), N=#vertices, L=#leaves, J=sum j_v.

All quantities except delta are nonnegative integers. No bound on N,L,J or radical cardinality is imposed.

## 2. Improved norm bound and entropy estimate

As in the prior circular-packet proof, f_v(X)=beta^delta_v gamma^w_v X^j_v prod_child f_child(X)-1 evaluates to p_v at X=beta^H. Clearing negative powers recursively shows P=beta^E0 c prod_root f_s is integral and P(beta^H)=beta^E0 A. If any j>0, P is nonconstant, and has a positive real root: a deepest positive-j node has constant term -1 and positive leading coefficient; propagate its positive root up the path, since the parent takes value -1 there and has positive leading coefficient. If no j>0, all node polynomials are positive constants, and A<=c beta^R.

For the norm, put u_v=beta^max(delta_v,0) gamma^w_v prod_child u_child+1, a_v=u_v-1. Induction gives ||f_v||_1<=u_v. Telescoping yields

    prod_roots u_s = prod_v beta^max(delta_v,0) gamma^w_v * prod_v(1+1/a_v).

Choose one child of each internal vertex, giving L disjoint paths of lengths l_i with sum N. Along each upward path a_parent>=a_child+1, so its correction product <=l_i+1. Thus ||P||_1<=c beta^R G, G=prod_i(l_i+1). Empty forest G=1. As in prior proof, a leaf of zero residual cost has delta=w=0, hence prime beta^(jH)-1. For beta=5 this is even; for beta=2 primality forces j=1 and H prime, and distinctness permits at most one such leaf. Every other leaf costs at least 1; therefore L<=R+1=B.

NEW: pad the path list with B-L zero lengths and use AM-GM, obtaining

    G <= (1+N/B)^B.                                      (1)

Moreover each vertex with j=0 costs at least 1 (because h+w>=1 and delta=h), so N<=R+J. The sum relation HJ=sum h-sum delta<=n+1+R=n+B gives

    H N <= H R+n+B <= 2 H B+n,
    G <= (3+n/(H B))^B.                                 (2)

Thus both the number of effectively marked vertices and the AM-GM path cost are used. The previous L log2(N+1) bound did not exploit this relation; (2) is particularly useful when H>=sqrt(n), since n/(HB)<=H/B. It remains valid for arbitrary signed rounding, arbitrary number of repeated heights and arbitrary branches. In the following all logarithms are real; exact finite constant checks use integer powers or rational comparisons.

## 3. Full sources and proper odd quotients

For A=U(beta)/V(beta) with positive-coefficient nonzero polynomials (nonnegative integer coefficients), recall the prior common circular cut. Let s be the number of support exponents of U,V modulo H and g the largest cyclic gap. Compress after a cut into residues 0..H-g, preserving a common factor at beta^H. If P is nonconstant, Z=P V1-beta^E0 U1 is nonzero by its value at a positive root of P, and Z(beta^H)=0. Any nonzero integral polynomial vanishing at x>=2 has norm>=x+1, by separating its leading term. This proves

    beta^g < beta^R(c G ||V||_1+||U||_1).

For full sources U=Y^n+1,V=1, s<=2. For proper quotients U=Y^n+1,V=Y^d+1,s<=3. In both cases c<=25, G>=1, so RHS<=beta^R*52*G. Since 52<2^6<=beta^6 and H<=s g, (2) implies

    H < s [R+6+B log2(3+n/(HB))].                        (3)

If P is constant, the bound A<=c beta^R gives n<R+6 for full source and n-d<R+6 for quotient from A>beta^(n-d)/2. In the quotient case if s>=2 use H<=n<=3(n-d)/2; if s=1 then H|d and H<=d<=n-d. Thus H<s(R+6) also in the constant case. This verifies (3) for ALL packet forests, including empty ones. Full s=1 when H|n; quotient s=1 when H divides both indices, s<=2 when H divides either.

In particular if H>=B, (3) gives the explicit relative scale bound

    H < s B [7+log2(3+n/B^2)].                           (4)

If H<B this bound holds trivially. For any fixed positive integer K, n<=K H^2, let C>=2s be an integer with

    2^C >= [128(3+KC)]^s.

Such C exists and is computable by integer comparisons. For x=H/B, (3) gives x<s[7+log2(3+Kx)]. The function x/s-log2(3+Kx) is increasing on x>=2s because ln 2>1/2, so x<C. If also R<=H/(2C), then H<C(R+1)<=H/2+C, so H<2C and **n<4K C^2**. This permits a positive fraction of H as residual rather than requiring R=O(n^theta) for theta<alpha. It requires neither fixed marks nor bounded number of distinct height values.

Sharper explicit square-root examples follow by using x log2(3+H/x) increasing for x>0 (derivative ln(3+H/x)-H/(3x+H)>0 up to a positive factor). For H^2>=n, assume H>=H0 and R/H<=r. Then B/H<=b=r+1/H0 and log term divided by H <= b log2(3+1/b). The following exact bounds contradict (3):

    packet          H0     r      b          log bound    s*(r+b*bound+6/H0)
    quotient        200    1/20   11/200     9/2          393/400 <1
    full            400    1/10   41/400     15/4         799/800 <1
    s=1             250    1/4    127/500    17/6         2981/3000 <1

Each logarithm bound is strict by raising rational 3+1/b to the denominator of the bound and comparing to the corresponding power of 2. Hence respectively n<40000, n<160000, n<62500. These are absolute caps on the specified local structural classes, even when R grows linearly with H. They are NOT universal a or e bounds.

## 4. Aligned primitive packets, unrestricted radical cardinality

For primitive A=Phi_(2bd)(beta) put k=omega(d), rad=rad(d), m=n/rad, T=2^max(0,k-1), degree B0=b phi(d). Positive Möbius numerator and denominator have at most T factors (1+Y^(bf)), with norm<=2^T and support exponents multiples of m. If H|m then g=H. Nonconstant P gives

    H < R+B log2(3+n/(HB))+T+7.                          (5)

Here c+1<=26<2^7. Constant P gives H<=m<=B0<R+7, using A>beta^B0/3 and A<=c beta^R. For the normalized factor lower bound, the negative-sign Möbius factors are a subset of (1+beta^-mv); the v=1 factor is <=3/2 and the sum over distinct v>=2 is <=1/2, hence their finite product is <3. Both branches imply (5).

If H^2>=n and H|m, then rad=n/m<=H. For any odd d, T^2<=rad: k=0 is immediate, and for k>=1 at least one prime is >=3 and each further distinct prime >=5, so rad>=3*5^(k-1)>=4^(k-1). Thus T<=sqrt(H). Now suppose H>=1024 and R<=H/4. Then B/H<=257/1024, log2(3+1024/257)<17/6, sqrt(H)<=H/32, 7<=7H/1024. The right side of (5), divided by H, is at most

    1/4+(257/1024)(17/6)+1/32+7/1024 = 6139/6144 <1.

Contradiction. Therefore **n<1048576** for H^2>=n, H|m, R<=H/4. No assumption bounding k, the other packet charges, or global transfer. In particular applies to an aligned top primitive binary factor, including a power-of-two index. Does not prove an aligned scale with this residual exists.

## 5. Five-source weighted norm, eliminating the logarithmic overhead entirely

When beta=5, gamma=2, every ordinary prime is odd, hence w_v>=1. In the norm proof a_v>=2^w_v; use this directly instead of splitting into paths:

    ||P||_1 <= c 5^D prod_v(2^w_v+1) <= c 5^D 3^W.

The last inequality is termwise 2^w+1<=3^w for w>=1, by induction. Since 3^10<5^7, put R5=D+7W/10. The norm is <=c 5^R5. The common circular cut now yields, for nonconstant P,

    5^g < 5^R5(c ||V||_1+||U||_1).

Full source c<=2, c+2<=4<5, so **H<s(R5+1)** (s<=2). Proper quotient 2c+2<=6<25, so **H<s(R5+2)** (s<=3). Constant branches obey these same inequalities: A<=c 5^D 2^W<=c5^R5, so n<R5+1 for full, n-d<R5+2 for quotient, and the same s argument in Section 3 applies. These results require no H^2>=n; any H<=n is allowed. For primitive aligned H|m, c+1<=3 and 2^T<=5^(T/2), hence **H<R5+T/2+2** (constant case H<=B0<R5+2). No leaf or root bounds are needed.

Consequences for H^2>=n:
* full R5<=H/3: H<6, hence n<=25;
* proper quotient R5<=H/4: H<24, hence n<576;
* aligned primitive R5<=H/2: H<R5+sqrt(H)/2+2. For H>=7, sqrt(H)<=H-4, contradiction. Thus H<=6 and n<=36.

For the actual five exponent e>=41 the first and third caps exclude such a scale at the full source or top aligned primitive packet respectively. The refined charge D+0.7W is much smaller than the earlier D+3W. This is a new norm estimate, not a proof of an unconditional favorable scale or uniform e bound.

## 6. Bounded/unbounded transfer and an obstruction to extracting a lattice from height budgets alone

Actual E transfer X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1), 2^Y<5^X<2^(Y+1), sum_D2 h=a-Y, sum_D5 own-base heights=e-X. With X<=X0, in a full binary forest W<=X0. If a lattice H^2>=a exists with D<=H/11, then for H>=330X0, R<=H/10. By Section 3, H<max(400,330X0), hence **a<max(400,330X0)^2**. D may itself increase linearly with H. For unbounded X, local theorem applies whenever the selected packet meets its residual fraction; no restriction on other packets. Neither existence is proved. A diffuse family can fail the hypothesis.

A precise diagnostic, not an actual prime forest: choose distinct odd prime exponents q<=L, a relaxed leaf height q and an extra height 1 parent for each, n=sum(q+1). Even imposing the prime-exponent necessity for pure Mersenne leaves and one ordinary parent per leaf, the numerical budget alone does not guarantee a good scale. For every integer sqrt(n)<=H<=n, for sufficiently large L we have H>=8. If H<=2L, Bertrand's postulate applied to floor(H/4)>=2 supplies an odd prime q in (floor(H/4),2 floor(H/4)) (and q<=L). Its distance to H times the nearest integer equals q>H/4. If H>2L, every height is below H/2 and residual equals n>=H. Thus **minimum D>H/4** for all these scales. These labels need not be primes; no genuine solution or admissible prime forest is asserted. It demonstrates that budget and distinct prime exponents, even with unary parent marks, cannot establish the required scale by themselves. The missing condition must use actual primality, ordinary unique supply and source divisibility, not just the numerical budget.

Original H2 and #1052 remain OPEN. Bounded X with dispersed heights, general multiray or infinite-leaf limits, and unbounded X with large residual in every packet all remain. No lower bound is treated as an increase in completion percentage. The next priority is genuine constraints coupling the source order with diffuse heights, or an all-family contradiction, not another finite congruence sieve.

## 7. Verification

`audit.py` and `independent.py` were each executed twice; JSON outputs matched byte-for-byte. Primary: 700 synthetic branching polynomial controls, 1980 negative offsets, 36 locally admissible actual source packets (7 full,12 quotient,17 primitive), 332 scales including110 nonconstant,36 five-source and15 aligned primitive; 64 exact critical endpoint comparisons; five relaxed exponent families. Independent: 245156 path compositions (balanced maximum), 16383 positive charge compositions,150 exact rational-polynomial checks (278 negative offsets), independent rational constants and sieve checks. All counts are finite regression controls, not H2 solutions or the proof of the universal statements. No prior tests recounted. The full mathematical argument is Sections 1-6. Lean candidate covers extracted arithmetic/count and weighted-product helpers, not complete polynomial or forest proof. Official checker and official submission not performed. See environment.log for local tool availability, and CI status separately. No old-repository operation or assignment change.
