# All-divisor order budgets for the odd five-exponent branch (2026-12-04)

Status M (mathematical deduction using the previously checked Matveev theorem), C (executed exact arithmetic controls), O (open). Original H2 remains open. Target: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Start ledger f48e74e08a932ed9ee5596f66c8fa8e3329cf127; source record 415f59307cc1fdff4b94a752a5bb85cc0a4c4b44 and VERIFICATION.md bcec3ec0a1c0ed584594f683baf2ca583a594cfb retrieved. The previous near-quadratic binary theorem and parallel paired-adic-growth report were read. This report develops a separate five-source all-divisor estimate, not a new binary lower bound. No preceding test count is recounted; preceding programs were not replayed this turn.

## 1. Setting and inherited facts

Positive a,e, distinct ordinary primes P other than 2,5, exact equation E:

    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p.

Assume odd e>1, gcd(e,15)=1 (original H2). Exact ordinary-prime supply gives complete disjoint forests. Base3 is a five-source leaf, all other ordinary primes 1 mod6. For p+1=2^h 5^w J_p, J_p is the product of immediate ordinary children. M5 is the product of J_p over nonbase true five-source roots. For every d>1 dividing e, the factor C_d=Phi_(2d)(5) is squarefree, odd, five-free and its primes have exact order 2d for 5, by the supply uniqueness. Different packets and the child products of distinct roots are disjoint. For any n>1 dividing e, define K_n=prod_(d|n,d>1) M_d, where M_d=prod_(p|C_d) J_p. Thus K_n|M5. The number of internal roots in packet d is r_d; R_n=sum_(d|n,d>1) r_d. Since every internal root supplies at least one distinct ordinary child 1 mod6, K_n>=prod_(i=1)^R_n(6i+1)>=6^R_n R_n!; in particular R_n<=log_2 K_n and ln K_n>=R_n ln R_n for R_n>=1. Use ell(x)=bitlength(x).

## 2. M1: general composite-packet order peeling

For arbitrary odd d>1|e put k=d/rad(d), N=phi(d), Q=C_d, rho=Q/5^N. By the exact Mobius product,

    rho=prod_(f|d)(1+5^(-f))^mu(d/f).

Nonzero terms have f>=k, hence |ln rho|<=sum_(f>=k)5^(-f)=(5/4)5^(-k)<=1/4. Thus rho<2, 0<|rho-1|<(5/2)5^(-k); nonzero because Q is a five-unit >1. This differs from the prime-power-only normalizer of the previous leaf-order-cap proof.

List roots p_1<...<p_s, let H,W be their sums of h,w and J=M_d. Exact root multiplication gives 2^H5^W J=Q F, F=prod(1+1/p)<2. Since p>=2d+1 and Q<=5^d+1, s<d, H,W<4d. Define f_j=prod_(i<=j)(1+1/p_i), S_j=3+ell(J)+sum_(i<=j)ell(p_i), and Lambda_j=2^H5^(W-N)J/f_j-1=rho F/f_j-1. For j<s, the multiplicative term has positive 2-adic valuation H-sum_(i<=j)h_i, so it is not 1. For j=s, Lambda_s=rho-1 is nonzero. The rational base J/f_j has logarithmic height and absolute logarithm <=S_j; the exponents of the bases 2,5,J/f_j have absolute values <=4d. The same rational three-log specialization of Matveev already recorded in leaf-order-cap-20261203 (safe coefficient 10^12, DOI 10.1016/j.jnt.2020.05.005, Theorem 2.1) gives ln|Lambda_j|>-10^12 S_j(1+ln(4d)). Since F/f_j-1<=2(s-j)/(p_(j+1)+1), the upper bound for j<s is 4(d+1)exp(-min(ln p_(j+1), k ln 5)); at j=s use (5/2)5^(-k). Comparing yields min(k,ell(p_(j+1)))<A S_j, and k<A S_s at completion, with A=2^43(1+ell(d)). For example 1+ln(4d)<=3+ell(d), ln(4(d+1))<=3+ell(d), and 2*10^12(l+3)+2(l+3)+1<2^43(1+l), l>=1. These are deliberately safe constants.

Set U_d=2^44(1+ell(d)), L_d=3+ell(M_d), P_d=L_d U_d^(r_d+1). If k>=P_d, repeat the last inequalities until the first leaf, encountering at most r_d internal roots. As A+1<=U_d, after j internal roots S_j<=L_d U_d^j. Exhaustion without a leaf contradicts k<A S_s. The first leaf has bitlength <P_d. A pure leaf p=2^h-1 has ord_d(2)|h-1, hence ord_d(2)<ell(p). For a mixed leaf, reciprocity gives h=1 because w>0 implies p=-1 mod5 and 5 square mod p, while its order is even. Then p=2*5^w-1 and ord_d(5)|w<ell(p). Thus k<P_d or one leaf order is <P_d.

For q odd prime not 3,5 define u_q=max(v_q(2^(q-1)-1),v_q(5^(q-1)-1)), always >=1. By ordinary order lifting, ord_(q^j)(beta)=ord_q(beta) q^max(0,j-v_q(beta^(q-1)-1)) for beta=2,5. The order modulo d is the lcm of the orders modulo its prime powers. Therefore T(d)=prod_(q^j||d) q^max(0,j-u_q) divides both orders and also divides k. We have proved, for EVERY d>1|e,

    T(d) < (3+ell(M_d))*[2^44(1+ell(d))]^(r_d+1).          (1)

No bound on other exponents, root counts, or descendant heights. This is an all-divisor extension of the previous prime-power peeling theorem, not an assumption that the actual prime alphabet is finite.

## 3. M2: exact aggregation over all divisors

Fix any n|e, n>1, factor n=prod q^m_q, put tau=tau(n), E=ln n, K=K_n, R=R_n, L=3+ell(K), U=2^44(1+ell(n)), t_q=max(0,m_q-u_q), and V=sum_(q|n) u_q ln q. Since M_d<=K and d<=n, (1) implies ln T(d)<=ln(LU)+r_d ln U. A direct divisor count (including the harmless d=1 term T(1)=1) gives

    sum_(d|n) ln T(d) = (tau/2) sum_(q|n) [t_q(t_q+1)/(m_q+1)] ln q.

Thus the principal budget is

    (tau/2) sum_(q|n) [t_q(t_q+1)/(m_q+1)] ln q
        <= R ln U+(tau-1)ln(LU).                           (2)

The same proof gives the sharper clipped inequality sum_(d|n,d>1) max(0,ln T(d)-ln(LU))<=R ln U. These bounds charge each true internal root once. Since t_q(t_q+1)/(m_q+1)>=m_q-2u_q, (2) implies

    E <= 2V+2ln(LU)+2R ln U/tau.                          (3)

Also if D=sum t_q ln q=ln(n/n0), n0=prod q^min(m_q,u_q), Cauchy-Schwarz and sum(m_q+1)ln q<=2E give

    D/E <= 2 sqrt(ln(LU)/E + R ln U/(tau E)).               (4)

This is a new simultaneous budget. It does not follow by using the global M5 bound independently in each prime-power packet, which would repeatedly charge the same root-count budget.

## 4. M3: fixed prime alphabet and quadratic logarithmic growth

Let n run over divisors of odd-e exact balances with primes in a fixed finite nonempty set S of admissible odd primes. Set V_S=sum_(q in S) u_q ln q, Lambda_S=sum_(q in S) ln q. Then V<=V_S, tau>=1+E/Lambda_S because at least one m_q>=E/Lambda_S. Also tau=O_S((1+E)^|S|).

Along any sequence n->infinity,

    liminf ln K_n / [tau(n) E (1+ln tau(n)/ln E)] >= 1/2. (5)

Proof: restrict to any subsequence where that ratio is bounded, else the claim holds. Then ln K_n=O_S(E^(|S|+1)), so ln(LU)=O_S(ln E) and ln U=ln E+O(1). Equation (3) gives R>=(1-o(1))*tau E/(2 ln E). Since ln K_n>=R ln R and ln R>=ln(tau E)-ln ln E-O(1), substitution proves (5). In particular tau>=E/Lambda_S implies

    liminf ln K_n/(ln n)^2 >= 1/Lambda_S.                  (6)

For a FIXED q take n=q^m; K_n is exactly the product of the m prime-power layer child products, irrespective of any other factors of e. Then (5) implies liminf ln K_n/(m^2 ln q)>=1. Hence m=O_q(sqrt(ln M5)), with no restriction on other factors. More generally if two or more fixed prime multiplicities are proportional to E, (5) yields an even higher power of E because tau grows as their product. This is conditional on exact balance, not a construction of such balances. No absolute bound on arbitrary M5 or e is claimed.

## 5. M4: explicit multiplicity and finite-alphabet caps

Let K>=M5 (or only K>=K_(q^m)), R0=max{r:prod_(i=1)^r(6i+1)<=K}, u=u_q. Previous mixed-leaf bound and exact dyadic valuation show every q^j layer with j>=2u has an internal root. Indeed a leaf-only q^j packet cannot consist only of pure Mersenne leaves: v2(C_(q^j)-1)=1+v2(q-1), whereas each pure leaf exponent h obeys q^j|(2^(h-1)-1), implying h>=v2(q-1)+2, and the count is even. A leaf-only packet therefore has a mixed leaf w>=ord_(q^j)(5)>=q^(j-u), contradicting w^2<q^j/2 for j>=2u. Hence m<=R0+2u-1. Put U0=2^44(1+(R0+2u-1)*ell(q)), L=3+ell(K), b=ceil(log_q U0), h=u+ceil(log_q (L U0)). From (1) in each layer j>h, q^(j-h)<U0^r_j<=q^(b r_j). Summation gives (m-h)_+((m-h)_++1)/2<b R0 when m>h. Thus the explicit safe integer cap

    m <= min(R0+2u-1, h+isqrt(2bR0)).                    (7)

All parameters are computable by integer multiplication. For q=43 (u=1) and K=10^12,10^100,10^1000,10^10000, R0=8,48,346,2653; the previous coarse cap R0+1 is 9,49,347,2654, and the combined new cap is 9,43,101,256. Some older special-prime bounds can be tighter at small K. Asymptotically R0=O(ln K/ln ln K), b=O_q(ln ln K), h=O_q(ln ln K), proving the explicit sqrt(log K) growth independently of the asymptotic proof.

Next assume all prime factors of n lie in S and K_n<=n^c for a positive INTEGER c (any fixed real polynomial bound can be enlarged to such a c). Put W=sum_(q in S)ell(q), Z=sum_(q in S)u_q ell(q), A0=1+2Z+2ell(c+3)+90(1+cW), B0=4+2cW. Let k0 be the least integer k>=1 such that 2^k>A0+B0(k+1). Then

    n < 2^(2^k0).                                         (8)

Proof: put l=ell(n). In base-2 logs, R<=c log2 n, tau>=log2 n/W, L<=3+cl, log2 L<=ell(c+3)+log2 l, log2 U<=45+log2 l. Apply (3) with log2 in place of ln: l<=A0+B0 log2 l. For l>=2^k0, choose j>=k0 with 2^j<=l<2^(j+1). By induction 2^j>A0+B0(j+1) (initial 2^k0>B0), contradiction. Hence l<2^k0. Example c=2, S={13}: A0=825,B0=20,k0=11, n<2^2048. S={13,19}: parameters in audit.json. This is effective, in contrast with a bare asymptotic argument, but not an unconditional cap. If n=e and M2<=a^b2 with fixed positive integer b2, the previous two-source A2 inequality a<log2(5)X+3+sqrt(5X/12)+(3/2)log2 M2, X<=e, then gives explicit a<max(16,2D0,9b2^2) with D0=3E0+3+ceil(sqrt E0), E0=2^(2^k0), using log2 a<=sqrt a for a>=16. This jointly bounds both exponents in the stated finite-alphabet polynomial-product class.

## 6. M5: growing alphabet and the truncated radical

Assume odd e->infinity with M5<=C0 e^C for fixed positive C,C0. Use n=e. Factorial bound implies R<= (C+o(1))E/ln E: if R is small this is immediate, else R ln R<=ln K<=CE+O(1). Thus R ln U/E<=C+o(1), and ln(LU)=O(ln E). Equation (4) shows whenever tau(e)->infinity,

    ln(e/e0)=o(ln e), e0=prod_(q^m||e) q^min(m,u_q).        (9)

If all q have u_q=1 (non-Wieferich to both 2 and 5), this is rad(e)=e^(1-o(1)). In that case the direct inequality t(t+1)/(m+1)>=2(m-1)/3 also yields ln(e/rad e)<=3ln(LU)+3R ln U/tau. These constraints concern the repeated part of the exponent, not a bound on the source primes.

Let y be the largest prime divisor of e. All q|e are 1 mod3: the quotient (5^q+1)/6 is q mod3 while its ordinary prime factors are 1 mod3. On any subsequence y=O(sqrt E), the distinct prime log sum is <=y ln y=o(E), hence tau>=E/sum ln q ->infinity. By (9), E<=sum u_q ln q+o(E). Since u_q ln q <(q-1)ln5 and sum of q-1 over integers q<=y, q=1 mod3 is <=y^2/6+O(y), we obtain

    liminf y/sqrt(ln e) >= sqrt(6/ln5).                     (10)

No prime number theorem is required. For sequences where the quotient on the left diverges, (10) is immediate. Thus a polynomial M5 upper budget rules out, for example, every family with largest exponent-prime <=(ln e)^theta for fixed theta<1/2. It is not a bound on all odd e. The previous even-e result already precludes polynomial M5 along unbounded even e; it is not recounted here.

## 7. Verification and limitations

`audit.py`: 533 exact cyclotomic products (220 composite-support), 1066 order divisibilities, 700 independent input allocations with 1658 per-coordinate inequalities, 274323 synthetic packet requirements of which 271716 positive deficits, 500 explicit cap endpoints, 25 parameter examples and 16 local multiplicity cap comparisons. `verify.py`: independent rational Mobius products, direct multiplicative orbits, modular valuation lifting, recursive divisor allocations, binary-search root-count requirements, endpoint checks; all shared counts and exact normalization ratios agree. The synthetic cases include deliberately reduced constants U for arithmetic stress tests; they are not claimed to be full E solutions. No finite computation proves Matveev or substitutes for the general argument above. Reproduce with RUN.sh. No Lean/lake executable present; no new kernel or axiom audit, no official submission or assignment change. External Matveev input is the same previously checked specialization; no new literature-wide novelty claim. M2,M5 may still grow faster than the stated budgets, and e with large new exponent primes remains possible. H2 and unrestricted finiteness are OPEN.

Sources: [previous leaf-order peeling](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/leaf-order-cap-20261203/README.md); [mixed-leaf bound](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/mixed-leaf-bound-20261203/README.md); [two-source A2](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/two-source-cap-20261203/README.md); [Matveev specialization](https://doi.org/10.1016/j.jnt.2020.05.005); [original H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2).
