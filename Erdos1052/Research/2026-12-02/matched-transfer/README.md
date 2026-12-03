# Erdős 1052 — simultaneous source pruning and strictly positive five-source net transfer

2026-12-02 JST. M = elementary mathematical proof, C = exact arithmetic regression, O = open. **No unconditional bound on a, and no new complete H2 exclusion, is claimed.** The research index was retrieved at blob 9f2b67a992aa5ffe9f874c499fa78db58c0702fc; fetching the shared ledger returned HTTP 429. Last previously confirmed ledger 712acf203d3d0911fb9752bed7880e770dab355e is not asserted current. No writes or further remote calls after 429. The pinned H2 target is b4cacd7f1dd8fc29de375938c713eb77fdb3a623, upstream parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. Previous charged-core archive's six checksum entries checked. Prior one-source deletion theorem and earlier lower bounds are not recounted. Current concurrent-research novelty audit is incomplete.

## 1. Assumptions and exact subsource balances

Let n=2^a 5^e prod_P p be an actual H2 solution. Here a,e>0, e>=41, 8 does not divide e, and the ordinary primes P are distinct and exclude 2,5. The exact balance is

    (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p.

Every ordinary prime has exactly one supplier. Put h(p)=v2(p+1), t(p)=v5(p+1), F(S)=prod_(p in S)(1+1/p). The two full source forests D2(a),D5(e) are disjoint, and F(D2(a))F(D5(e))<2. For c|a with a/c odd and f|e with e/f odd, 2^c+1 divides 2^a+1 and 5^f+1 divides 5^e+1. Their actual ordinary-prime downward closures S2(c),S5(f) are subsets of the corresponding full forests, hence disjoint with unique supply. They are deterministic closures, not arbitrary selected subsets.

Define four integers:

    x2(c)=v5(2^c+1)+sum_(S2(c)) t,
    y2(c)=c-sum_(S2(c)) h,
    x5(f)=f-sum_(S5(f)) t,
    y5(f)=sum_(S5(f)) h.

Exact cancellation gives

    U2(c)=(1+2^-c) F(S2(c))=5^x2(c)/2^y2(c),
    U5(f)=(1+5^-f) F(S5(f))=2^(y5(f)+1)/5^x5(f).

Write ell(x)=floor(log2(5^x)), T(x)=5^x/2^ell(x) for positive integers x. We prove that for EVERY eligible c>=2 and f>=1,

    x2(c)>=1, x5(f)>=1,
    y2(c)=ell(x2(c)), y5(f)=ell(x5(f)),
    U2(c)=T(x2(c)), U5(f)=2/T(x5(f)).                 (1)

In the exceptional case c=1, the closure is {3}, x2=0,y2=-1,U2=2.

### Binary normalization

The full five source necessarily includes the base forest of 5^b+1, b=2^v2(e) in {1,2,4}. For these three possibilities the forest and F-value are {3},4/3; {13,7},16/13; {313,157,79},320/313. Thus F(D5(e))>=320/313. For c>=6,

    1<U2(c)<(65/64)*(313/160)<2.

This uses F(S2(c))<=F(D2(a))<2/F(D5(e)). For c=2 the binary source is 5 with no ordinary vertices, U2=5/4. Values c=3,4,5 cannot occur in these divisor closures: 2^3+1=9 violates ordinary squarefreeness, 2^4+1=17 forces 18 containing 3^2, and 2^5+1=33 contains both 3 and 11, while 11+1 supplies 3 again. Since x2>=0 and U2 is strictly between 1 and 2, x2=0 (an integral power of 2) is impossible. The first half of (1) follows by taking logarithms, with no numerical approximation.

### Five normalization

The base forest implies y5(f)>=1. The bound F(S5(f))<2 gives 1<U5(f)<2(1+5^-f)<=12/5. If x5(f)<=0 then U5>=4, impossible. Thus 1<=x5(f)<=f. If U5>=2, the positive integers 2^y5 and 5^x5 would satisfy 2^y5>5^x5 (equality impossible by prime factorization), hence

    U5>=2(1+5^-x5)>=2(1+5^-f).

Contradiction. Therefore 1<U5<2 and y5=ell(x5). All arguments are elementary, independent of any bound on a,e,X, vertex count or labels.

## 2. Necessary and sufficient simultaneous reduction criterion (M)

For every eligible c,f, the integer

    n(c,f)=2^c 5^f prod_(p in S2(c) union S5(f)) p

has exactly those ordinary squarefree prime factors. Its unitary divisor-sum ratio is U2(c)U5(f). By (1), for c>=2 this is 2*T(x2(c))/T(x5(f)). The map T is injective on positive integers: equality would equate an integral power of 5 to an integral power of 2, so both exponents vanish. At c=1 the ratio exceeds 2 and x2=0<x5. Consequently

    n(c,f) is unitary perfect  iff  x2(c)=x5(f).      (2)

Equivalently y2(c)=y5(f), because ell is strictly increasing. Thus a match of a SINGLE integer is sufficient, with no separate check of the other transfer balance. This is an exact subsource reduction for every original solution, not an assumption on its structure. It generalizes the earlier deletion of charge-zero binary packets (take f=e, x2(c)=X).

If f>=41, every matching cut is itself an ORIGINAL H2 solution. The e residue exclusions of odd multiples of d and the excluded l divisibilities inherit to odd-quotient divisors; 8 not dividing e inherits. If f is odd, 5^f+1 has 3-adic valuation 1 by unique supply. All ordinary source primes except 3 are 1 mod3, or their successor would supply 3 twice. Dividing (5^f+1) by 6 gives a number congruent to 1 mod3 and also congruent to f mod3, by the binomial expansion of (-1+6)^f modulo 18. Hence f=1 mod6. For c odd, 2^c+1 similarly contains 3 exactly once and no 5; (2^c+1)/3=c mod3=1 mod3 using (-1+3)^c modulo9. Thus c=1 mod6. The original mod10 and mod14 exclusions for odd a are inherited as 5 and 7 nondivisibility. For c even all forbidden mod6,10,14 residues are odd. The dyadic conditions inherit because a/c is odd. The matched cut has all required original H2 conditions (including prime-square condition), with no reliance on the earlier odd-a charged-packet lemma. If f<41, (2) proves a unitary-perfect number but NOT an original H2 solution.

## 3. Every five-source packet has strictly positive net transfer (M)

Put e=b*u, b=2^v2(e) in {1,2,4}, u odd. Let Q_d=Phi_(2bd)(5), d|u, with complete ordinary forest E_d. Let H_d=sum_Ed h, A_d=sum_Ed t. The packets are disjoint by exact ordinary supply. The base packet contains the sole source factor 2; every nonbase packet is odd and coprime to 5. Define

    V_d=b*phi(d)-A_d.

Then x5(f)=sum_(d|f/b) V_d. The base V_1 is 1,2,3 respectively for b=1,2,4. For d>1, Q_d>1 (e.g. each complex cyclotomic factor 5-zeta has modulus >=4), so H_d>=1. Set R_d=Q_d/5^(b*phi(d)). Exact cancellation gives

    F(E_d)=2^H_d/(5^V_d*R_d).

From the Mobius product, with M=b*d/rad(d),

    R_d=prod_(s|rad(d))(1+5^(-M*s))^mu(rad(d)/s).

Ignoring factors with negative exponent, the positive increments have finite sum < 1/(5^b-1). Since prod(1+x_i)<=1/(1-sum x_i) for nonnegative x_i with sum<1,

    R_d<(5^b-1)/(5^b-2)<=F(E_1).

The last comparison is exact for b=1,2,4 (equality at b=1 before the strict inequality). If V_d<=0, then F(E_d)>=2/R_d>2/F(E_1), contradicting F(D5(e))<2. Thus EVERY V_d>=1. This removes any possibility of negative five-packet contributions canceling positive ones. It is a direct proof, not a numerical lower-bound campaign. Some resulting divisor-count bounds may overlap prior research; they are not counted as new exclusions.

On the binary side x2(c) is the sum of the nonnegative packet charges W_d of its included divisors, as before. Hence if c1|c2 with odd quotient, x2(c1)<=x2(c2), and equality occurs exactly when every added packet has charge zero. For f1|f2 with odd quotient>1, x5(f1)<x5(f2), because at least one new packet has V_d>=1. These statements hold even when X varies and is arbitrarily large.

## 4. Consequences across different actual H2 solutions (M)

Suppose two actual original solutions have exponents (a1,e1),(a2,e2), with a1|a2 and a2/a1 odd. If e2|e1 with e1/e2 odd and >1, the complete binary closure of a1 is included in the second source, giving X1<=X2. But the complete five closure of e2 is included in the first source, giving X2<X1 by strict positivity of all V_d. Contradiction. Thus opposing strict odd-divisibility of the two exponent pairs is impossible, WITHOUT a fixed-X assumption. For e1=e2 the prior same-transfer binary rigidity applies (not reproved here). This forbids one type of comparability; arbitrary incomparable exponents and pairs increasing in both directions remain possible as far as the present proof shows.

Every solution can be reduced by (2) to a minimal original solution under simultaneous odd-divisor cuts with f>=41; such a cut strictly decreasing e also strictly decreases X. The earlier one-source core is the special case keeping e fixed. There is no guarantee of a proper simultaneous cut with f>=41, and no uniform bound on the preimages of a minimal solution under cuts that change X. In particular minimality does not prove finiteness of all solutions. This is a reduction criterion, not an unconditional upper-bound theorem.

## 5. Precise limitation of the reduction: scalar packet models with arbitrarily large a

The following deliberately omits primality and actual ordinary-prime closures. It is NOT a counterexample to H2 and NOT a forest model with prime labels. It tests ONLY aggregate packet ratios, transfer budgets, exponent filters, and the matching-cut conditions.

Take X=38, Y=88=floor(log2(5^38)), e=43 (prime), a=2p where p is any odd prime >=47. All exponent-only original H2 filters hold, and X>=21. There are two binary packet indices 1,p and two five packet indices 1,43. On the binary side the base factor is 5, charge1, H=0, F=1. Assign the nonbase Q2=(2^a+1)/5, H=a-Y, W=X-1. On the five side the base factor is 6, H=2,T=0,F=4/3, V=1. Assign the nonbase Q5=(5^e+1)/6, H=Y-2,T=e-X, V=X-1. All valuation budgets are nonnegative integers. The assigned ratios are

    F2=2^(a-Y)*5^(X-1)/Q2 = T(X)/(1+2^-a),
    F5_nonbase=2^(Y-2)*5^(e-X)/Q5 = 3/[2*T(X)*(1+5^-e)].

The exact inequality 11/10<T(38)<6/5 ensures both nonbase ratios exceed 1; their assigned full product with the five base satisfies the exact normalized total balance 2. The transfer sets on both sides are exactly {1,X}, with match at (2,1) and (a,e). The first match is outside original H2 because f=1. The charged core is a, and no proper match with f>=41 is available. Since primes p are unbounded, aggregate ratios and the reduction criterion by themselves cannot bound a even at fixed X,e.

The scalar construction also permits X unbounded. Because log2 5 is irrational, its fractional multiples are dense in [0,1], so infinitely many positive integers X have 11/10<T(X)<6/5. For each such X>=21 choose a=2p>ell(X) with p an odd prime, and e a prime congruent to 1 mod6 greater than max(X,18013,41). Such primes exist unboundedly: for any finite collection of primes congruent to 1 mod3, take N divisible by 3 and all of them; a prime divisor of N^2+N+1 is neither 3 nor any listed prime and has order 3 for N, hence is 1 mod3 and odd. The same assignments have all nonnegative integer budgets, both ratios >1 and the exact aggregate total balance. All exponent-only original filters hold. Again, NO claim of actual squarefree source factorization, admissible forest labels or any actual H2 solutions. These examples demonstrate why positivity of the packet weights and common-cut analysis do not alone solve the unbounded-X regime either.

## 6. Verification and scope

Primary audit.py uses cached exhaustive integer trial division, direct cyclotomic quotient recurrence, exact Fraction, and actual closure of all small compatible sources with 1<=a<=36, 1<=e<=16, 8 not dividing e. Independent verify.py uses a prime sieve, breadth-first closure, direct divisor lists, independent repeated-power logarithm floors and Mobius product evaluation. Both agree on 11 compatible source pairs, 18 possible cuts, and the three actual unitary-perfect examples 60,87360,146361946186458562560000; these have e<41 and are controls, not new solutions. There are NO compatible nonbase five-source packets in this small range: the actual strict-divisor-relation counter in the primary output is 0. To avoid overstating coverage, the nonbase positivity inequality is tested separately on 1497 exact normalized cyclotomic ratios for b=1,2,4 and odd d=3..999, not as actual prime forests. 64 fixed-X and 35 variable-X scalar models agree in both implementations. The finite regression tests do not prove the universal results; the explicit elementary proofs above do. No Lean/lake executable was available; new K=0, axiom audit not run. No official PR/assignment/lease/beat/note changes. Open: bound the charge-carrying source orders or contradict all actual divergent solution sequences. The new criterion does not settle either fixed-X infinite antichains or unbounded X. No complete-proof percentage claimed.
