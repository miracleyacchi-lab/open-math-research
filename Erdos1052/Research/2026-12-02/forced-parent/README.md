# Erdős 1052 — forced parent in pure negative binary packets, and a uniform odd-part cap

2026-12-02 JST. M = mathematical proof, C = exact computation, O = open. The original H2 remains open. No new Lean kernel acceptance. The new argument uses the actual complete source packets, not another finite sieve of candidate a values. The latest shared-ledger/index retrieval in this run failed HTTP 429; the last successfully retrieved ledger in the earlier conversation was blob 712acf203d3d0911fb9752bed7880e770dab355e, and index 9f2b67a992aa5ffe9f874c499fa78db58c0702fc. They are not claimed current. Original H2 pinned target b4cacd7f1dd8fc29de375938c713eb77fdb3a623, upstream parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. Prior proof `prime_power_budget_20261202/README.md`, blob 337e14192100397bb40bacfb9515b8969cf0e82c, establishes the forced Mersenne leaf for pure even prime-power packets and a b-dependent multiplicity bound. The present new step forces its parent and removes the dependence on b=2^v2(a) for k>=3. No literature-wide novelty claim; newness relative to the locally available prior research, not an exhaustive novelty audit of the unavailable latest ledger. Earlier 657 relaxed-prefix counts are not counted again.

## 1. Definitions and hypotheses

Assume the positive exact balance

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1)5^e prod_{p in P}p,

where P consists of distinct primes other than 2 and 5, and 8 does not divide e (as in original H2). Valuation at each ordinary prime gives unique supply and complete disjoint source forests D2,D5. For every p let h(p)=v2(p+1), t(p)=v5(p+1), and children the ordinary prime factors of p+1. All edges point from a larger parent to a smaller child. Put a=b*u, b=2^k, k>=3, u odd. Since b is divisible by 4, the binary source is 5-free. For every d|u set

    Q_d = Phi_(2*b*d)(2),  W_d = sum t in its complete forest,
    H_d = sum h in that forest, F_d = prod (1+1/p) in that forest.

The Q_d multiply to 2^a+1; their prime supports and complete forests are disjoint by the exact supply equation. Thus sum W_d=X (the binary-to-five transfer), prod F_d=F(D2)<2, and the exact packet ratio is

    F_d = 2^H_d 5^W_d / Q_d.

The base Q_1=2^b+1 is 2 mod3. At least one ordinary root beta is 2 mod3 and its successor supplies 3. Uniqueness forces beta to be the sole such ordinary prime and 3 to be in the base forest; every nonbase forest is 3-free and all its vertices are 1 mod3. Indeed any other 2 mod3 prime would supply 3 again. A packet is called pure when W_d=0. In a pure nonbase packet all vertices have odd h(p) (since all ordinary children and p itself are 1 mod3), and every leaf is 2^h-1 with odd h>=3. Prime leaf labels are distinct. If 2^h-1 is prime, h is prime by the usual factorization for composite h.

## 2. Forced leaf and forced parent for every pure negative packet (M)

Let c=d/rad(d), x=2^(b*c), M=b*c, y=1/x, sigma=mu(rad(d)) in {-1,1}. Write R=Q_d/2^(b*phi(d)). Cyclotomic inversion gives

    R = prod_{j|rad(d)} (1+y^j)^mu(rad(d)/j).

The first factor j=1 is (1+y)^sigma, and all other j are odd >=3. With S=y^3/(1-y^2), the sum of all their y^j is <=S. The elementary product inequality prod(1-z_i)>=1-sum z_i and 1+z<=1/(1-z) give

    (1+y)^sigma*(1-S) <= R <= (1+y)^sigma/(1-S).

These bounds are uniform in d and all root counts. M>=8 here, so 0<y<=1/64 is safe. The bounds imply sign(R-1)=sigma and 1/2<R<2; for instance (1+y)*(1-S)>1, since y+y^2<1. If W_d=0, the identity F_d=2^(H_d-b*phi(d))/R with 1<F_d<2 forces H_d-b*phi(d)=1 if sigma=+1 and 0 if sigma=-1. (Q_d is a nontrivial odd integer, so F_d>1.)

### Positive pure nonbase packets are impossible

In any finite 3-free pure forest, partition vertices into upward paths from distinct leaves by selecting one child per internal vertex. Since parent q>=2p-1,

    (q+1)/q <= [p/(p-1)] [(q-1)/q].

Telescoping gives whole-path product <=(ell+1)/(ell-1). Separating the potential leaves with h=3,5 and using every odd h>=7 gives total upper

    U_pure=(4/3)*(16/15)/(1-1/48)=1024/705 < 3/2.

(The sum of 2/(ell+1) for all odd h>=7 is 1/48.) The positive packet bound R<4/3 follows directly from (1+y)/(1-S)<= (65/64)/(1-1/64^2)<4/3. Thus F_d=2/R>3/2, contradiction.

### Negative pure packets have a prescribed edge

For sigma=-1, W_d=0, the above bounds give

    (1+y)*(1-S) <= F_d=1/R <= (1+y)/(1-S) < 1+2y.

The last strict inequality follows from 2y^3+2y^2<1. Any leaf with h<=M-1 has (1+1/ell)>1+2y, since ell<=x/2-1; h is odd and M is even. Thus every leaf exponent is >=M+1.

Claim: ell0=2^(M+1)-1 is a leaf and its actual parent is p0=2^(M+2)-3=2*ell0-1. If ell0 is absent, all leaf exponents are >=M+3, so the same path estimate bounds F_d by 1/(1-y/3), since sum 2^(1-h)=y/3. If ell0 is present but does not have parent p0, any next parent along its assigned path is >=8*ell0-1: pure unary has odd h, and excluding multiplier 2 leaves multiplier >=8; branching gives multiplier >=2*7>=14. If the path ends at ell0 it contributes still less. The remaining path product from such a parent is at most (q+1)/(q-1), giving for the entire ell0 path

    (ell0+1)/ell0 * (8*ell0)/(8*ell0-2)
      = 1/(1-5*y/8).

Every other path contributes together at most 1/(1-y/3). Therefore both failure cases imply

    F_d <= U=1/[(1-5*y/8)*(1-y/3)].

But (1+y)*(1-S)>U. Exact algebra verifies

    ((1+y)*(1-S)*(1-5*y/8)*(1-y/3)-1)*(1-y^2)
      = -y*(y+1)*(5*y^4-18*y^3+y^2+19*y-1)/24 > 0.

The quartic is negative for 0<y<=1/64 by 5/64^4+1/64^2+19/64<1, after dropping its negative cubic term. All denominators are positive. This contradiction proves the claimed forced edge with no bound on depth, branching, charge sizes elsewhere, or number of leaves. In particular M+1 is prime, and p0 must be prime. The statement covers all negative cyclotomic packets, including nonsquarefree d, not just prime-power quotients.

## 3. All squarefree packets charged; uniform multiplicity and divisor-count caps (M)

The base is charged: if W_1=0, its ratio is 2/(1+2^-b), while the five-source forest contains a fixed complete component from e mod8, giving F(D5)>=min(4/3,16/13,320/313)=320/313. Their product exceeds 2 for b>=8, contradiction to exact balance. The three base components are respectively 3, 13->7, and 313->157->79.

For squarefree nonbase d, M=b. Positive sign pure is already impossible. For negative sign pure, the previous lemma requires both M+1=2^k+1 and 2^(M+2)-3 to be prime. If k>=3 is not a power of 2, write k=r*s with odd r>1; 2^s+1 is a proper divisor of 2^k+1. If k is a power of 2, then k>=4 is divisible by4; b=2^k=6 mod10 and 2^(b+2)-3=0 mod11 (2^8=3 mod11), and that integer is greater than11. This exhausts all k>=3. Thus every squarefree packet, including d=1, consumes at least one transfer unit.

The forced edge also gives, for any pure negative packet,

    M != 2 mod3, M != 4 mod5, M != 1 mod5.

The first two exclusions use M+1 composite, the third uses M even and 2^(M+2)-3 divisible by11. For a prime q|u and d=q^j, M=2^k q^(j-1). If k is odd and q!=3, all odd j are charged by M=2 mod3. If k odd and q=3, all even j are charged because 2^k and 3^(j-1) are in {2,3} mod5, hence M in {1,4} mod5. If k even and q!=5, all odd j are charged because both factors are +/-1 mod5. If k even and q=5, all even j are charged by M=2 mod3. In every case j=1 is already charged by the squarefree argument. Hence at least ceil(m_q/2) of the q-power packets, including the first, are charged.

Writing r=omega(u) and m_i=v_{q_i}(u), disjoint packet charges give

    X >= 2^r + sum_i (ceil(m_i/2)-1)
      = 2^r-r + sum_i ceil(m_i/2),
    Omega(u) <= 2*(X-2^r+r) <= 2*(X-1).

The empty product u=1 is covered by X>=1. Thus if Pplus(u) denotes the largest prime divisor (Pplus(1)=1), u<=Pplus(u)^(2*(X-1)). Unlike the old b-dependent prime-power budget, this estimate is uniform in k, uses arbitrary vertex sizes and forest shapes, and does not assume fixed e.

### Extra divisor count cap from collisions

For fixed c=d/rad(d), every pure negative d forces the same actual leaf ell0=2^(b*c+1)-1. At most one such packet can be pure, because their ordinary forests are disjoint. There are prod_i m_i possible c values (the exponent of q_i in c is between 0 and m_i-1). c=1 is excluded completely. When r is even and c has full support, there is only one d with that c and its sign is positive, so it cannot be pure. There are prod_i(m_i-1) full-support c. Thus for r>=1,

    tau(u) <= X + prod_i m_i - 1 - [r even]*prod_i(m_i-1).

Equivalently, X>=tau(u)-prod_i m_i+1+[r even]*prod_i(m_i-1). If r is even, or any m_i=1, every group with a potential pure packet has size>=2, so tau(u)<=2X. For r>=2 the arithmetic-geometric mean inequality applied to the singleton-omission terms of prod_i(m_i+1) yields

    tau(u)-prod_i m_i >= sum_i prod_{j!=i} m_j >= r*(prod_i m_i)^((r-1)/r).

Therefore tau(u)<= X-1+((X-1)/r)^(r/(r-1)). For squarefree u the stronger tau(u)<=X follows immediately. These are genuine upper bounds on the odd-part complexity, but do not bound X or the largest prime factor of u.

## 4. A finite dyadic obstruction for the exceptional root (M/C)

For a binary ordinary root p, ord_p(2) has two-adic valuation k+1, since 2^a=-1 mod p. Hence p=1 mod 2^(k+1), in particular p=1 mod8. The supplementary law of quadratic reciprocity gives (2/p)=1, so the order divides (p-1)/2 and p=1 mod 2^(k+2). Let beta be the unique exceptional root supplying 3, as in Section 1. Its h=1. Add the local structural hypothesis that all its direct ordinary children other than 3 are pure leaves 2^h-1 (no restriction on other components). Let t=v5(beta+1). We have

    beta+1=2*3*5^t*prod_i (2^h_i-1).

All h_i are distinct odd primes >=3. Mod4 in (beta+1)/2=1 mod2^(k+1) shows the number of these children is odd. Thus for every K<=k+1,

    5^t = -(3*prod_{h_i<K}(1-2^h_i))^(-1) mod 2^K.

Larger exponents disappear from the product; no size cutoff on children is assumed. By LTE v2(5^(2^j)-1)=j+2, so 5 generates exactly the units 1 mod4 and t is determined modulo 2^(K-2) for each subset of the eligible small Mersenne exponents. Exact trial division of every candidate h<K and 2^h-1, then exact 2-adic bit lifting, gives the complete necessary residue classes. Independent baby-step giant-step checks all classes. Results:

| K | eligible h | classes | minimum nonnegative t | if 7 and 31 already supplied elsewhere |
|---|---|---:|---:|---:|
|21|3,5,7,13,17,19|64|7485|7485|
|25|3,5,7,13,17,19|64|40253|40253|
|34|3,5,7,13,17,19,31|128|25788341|159423805|

All residues are odd; this also follows immediately from mod8. The minima are minima of complete congruence classes, not a numerical search cutoff on t. They are necessary, not sufficient for beta to be prime or for its root product to be complete. H2 allows only k=20,24,or >=33 in the high-dyadic branch. Consequently the entire class where the stated direct-child condition holds and t<=7484 is excluded, for every e,X and odd part u. If t<=25788340, k>=33 is excluded, leaving k=20 or24. In particular, for any fixed transfer cap X<=X0 and largest odd exponent-prime cap Pplus(u)<=P0, together with that direct-child hypothesis and t<=25788340, the above proven upper bounds imply

    a <= 2^24 * P0^(2*(X0-1)).

If X0<=7484 then the whole high-dyadic class is empty, since t<=X. None of these additional hypotheses is asserted to hold for all original H2 solutions.

## 5. Verification and limitations (C/O)

Run `python audit.py > verification.json; python verify.py > independent.json` (Python 3.10+, standard library). Exact primary checks: 198 envelope tests, 123 cyclotomic identities/sign controls, 98 k-factorization/mod11 controls, 240 residue-rule controls, 1364 abstract grouping cases. Independent check uses direct cyclotomic recursion rather than Mobius product, independently verifies 123 packets, 4224 modular controls, and all 256 necessary exceptional-root residue classes by baby-step giant-step rather than bit lifting. The universal arguments in Sections 2 and 3 do not rely on extrapolating these finite tests. All ordinary-prime tests used for small exponents in Section 4 are complete trial division. See verification.json and independent.json; RUN.sh repeats both and compares byte equality. No Lean/lake executable; no new kernel acceptance or axiom audit. Prior joint-parent certificate hashes were checked locally. A diagnostic attempt to force all low nonleaf vertices to D5 in the 657 prior relaxed prefix classes did not contradict F(D5)<3/2; no exclusions claimed from it. No official assignment, submission, lease, beat or note changes.

O: the large-transfer case, arbitrary largest prime factor of u, unbounded k outside the local exceptional-child condition, and a=2 mod4/odd branches remain open. No unconditional absolute upper bound for a. The main new forced edge and uniform odd-part bounds are not just a larger finite exponent sieve, but do not establish finiteness unless the remaining unbounded variables are controlled. The next step must address exact source support when these variables grow together.

Sources: the original pinned H2 and previous unique-supply/prime-power-budget results; S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, https://www.fq.math.ca/Scanned/27-5/graham.pdf (chain inequality only; Graham's classification of squarefree odd part is not applied to H2). All other arguments above are given explicitly.
