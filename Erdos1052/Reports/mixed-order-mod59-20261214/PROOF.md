# Mod-59 uniform mixed-order packet obstruction (2026-12-14 JST)

Paper proof, with executed exact arithmetic checks. No official node closed. Baseline LEDGER.md blob d0418061881454c89e527b6829399b8db1f8e6e3, targeted keyword audit, and prior primitive-prefix-mixed-mod11-20261214/PROOF.md read. Credit prior exact dyadic valuation and forced prefix. This is a different modulus and a uniform mixed-order argument; no comprehensive archive or worldwide novelty claim.

## Statement

For an actual single-five unitary perfect number, write n=2^a 5^e product_P p, e=b*u, b=2^c, u odd, e>=2, P distinct ordinary odd primes other than 5. The balance is (2^a+1)(5^e+1)product_P(p+1)=2^(a+1)5^e product_P p. Each ordinary prime has a unique supplier and ordinary edges strictly decrease. Thus the packets Q_d=Phi_(2d)(5^b), d|u, give disjoint complete forests of ordinary primes; L_d>=1 (Q_1 has odd part >=3); L5=sum_d L_d.

Let V be the full part of u consisting of primes q not 0 or 1 modulo 29, r=omega(V). Then uniformly over c, all multiplicities, all other exponents and all genuine solutions,
 L5 >= tau(u)+(1/63-o(1))*tau(V), as r -> infinity.
This includes u all of whose exponent primes are 1 mod5, provided enough are not 0 or 1 mod29. In the subcase where the number of q|V with even order mod29 tends to infinity, 1/63 improves to 1/13. If all q|V have order7 mod29, it improves to 1/7. No absolute a,e,L,K cap asserted.

## 1. Forced prefix screen

Inherited v2(Q_d-1)=s=1+c+v2(phi(d)) for d>1. To recall: for R=rad(d), z=d/R, put lambda=b*z*log_2adic(5). Its valuation is c+2. The log of (1+exp(lambda*w))/2 is lambda*w/2 plus (1/2)log(1+(cosh(lambda*w)-1)/2). Coefficients of w^(2j) in the latter have v2>=2j(c+1)-1-floor(log2 j)>=2c+1 by the convergent series and Legendre. Mobius moment product_(q|R)(q^(2j)-1) has valuation >=v2(phi(R))+omega(R). Hence linear term has exact valuation s and nonlinear terms higher. Q_d=1 mod4 by evaluating at 1, so log preserves valuation. If L_d=1, Q_d is prime and all labels P_i=1+(Q_d-1)/2^i, 0<=i<=s-1, are forced primes: for i<s-1 they are 1 mod4 and 1 mod5, so the only ordinary child is (P_i+1)/2.

2 has order58 mod59 (2^29=-1 and 2^2!=1); 5 has order29. If s>=58 and Q_d!=1 mod59, some i in 0..57 has 2^i=1-Q_d mod59; P_i divisible by59. The lower bound Q_d>=(5^b-1)^phi(d)>=2^(2*b*phi(d)) and b*phi(d)>=2^57 ensures P_i>59. Contradiction. In particular every d with omega(d)>=57 and Q_d!=1 mod59 has L_d>=2, without consuming a residual supply of 3.

## 2. Exact polynomial log formula

In F_29 let ell(y)=discrete log base 2 mod59 reduced mod29. Define f(x)=ell(1+5^x) for x in F_29^*. Its exact interpolation polynomial (degree <=27) is:
 f(x)=3x+10x^4+21x^6+4x^8+12x^10+6x^12+27x^14+24x^16+25x^18+23x^20+7x^22+17x^24+17x^26.
Verified by evaluating all 28 points and independently recovering coefficient c_h=-sum_(x=1)^28 f(x)x^(-h) mod29. Constant coefficient zero; only odd mode is h=1. Let H denote the 13 nonzero modes and c_h the coefficients above. For d|V, write j_i=v_(q_i)(d), and define F_h(q,j)=1 for j=0, q^(h(j-1))*(q^h-1) for j>=1 in F_29. The Mobius product and moment identities give
 ell(Q_d)=sum_(h in H) c_h b^h product_i F_h(q_i,j_i).
This includes d=1 formally. All factors 1+5^x are nonzero mod59 because 5 has odd order. No q_i=0 mod29. Since q_i!=1 mod29, F_1 never vanishes.

Split the q_i into E (even multiplicative order mod29) and O (order7). The only possible nontrivial odd order dividing28 is7. For q in E, h even, F_1(q,j),F_1(q,j+1) is linearly independent from F_h(q,j),F_h(q,j+1) unless the latter vector is zero: at j=0 the determinant is q^h-q!=0, and at j>=1 use the ratios q and q^h. Thus there is a linear functional on the two choices killing the even mode but not mode1.

For q in O, all F_h with h congruent mod7 are identical, including at j=0. The class of h=1 contains exactly 1,8,22. Its combined coefficient, before multiplying O factors, is
 A=sum_(h in {1,8,22}) c_h b^h product_(q_i in E) F_h(q_i,j_i).
If E empty, A=b*(3+4*b^7+7*b^21), nonzero: b^7 in {1,12,17,28} and respective bracket values {14,25,10,21}. This is true for every nonzero b mod29, not only dyadic b.

Claim: independent uniform exponent choices for E give A!=0 with probability >=1/9, uniformly over all multiplicities. If >=2 E indices, choose two, and partition each full exponent domain into adjacent blocks of length2, except for one length3 if needed. Fix other exponents and the chosen two blocks. Take any consecutive pair in each block; apply the two separating linear functionals above, killing h8 with one and h22 with the other. Linear term remains nonzero. Thus some assignment in the block is nonzero, probability >=1/9. If exactly one E index, partition its full domain into an initial block of size 1..3 containing zero and remaining positive consecutive triples. At zero A nonzero by the table. On any positive triple the expression is a sum of <=3 distinct exponentials q^(hj) with mode1 nonzero and distinct from even modes, so Vandermonde gives some nonzero. Probability >=1/3. If none, probability1. This proves claim without assuming bounded multiplicity.

## 3. Uniform mixing over a large residue class

Suppose a set of n indices has common residue g (either even order or order7). Sample independently uniform exponent j_i in 0..k_i. Partition into adjacent pairs (0,1),(2,3),... with at most one singleton. Reveal blocks, not choices within pairs. Each index is in a pair with probability >=2/3, so Chebyshev gives probability < n/3 active <=9/(4n). Choose the larger of the two pair types (0,1 or both positive), so at least n/6 independent fair binary choices, condition on all other choices. Write J for the number of second choices; J is Bin(m,1/2) with m>=n/6. The distribution J mod28 differs from uniform in total variation <=(27/2)exp(-2m/28^2), by Fourier on C28 (cos(pi/28)<=1-2/28^2). Probability J=0 <=2^(-m).

For positive pairs the log expression is sum_h B_h (g^h)^J, where base F_h factors are included in B_h. For (0,1) pairs it is sum_h B_h(g^h-1)^J. In the second case discard zero eigenvalues for J>=1. The remaining bases in F_29^* give a periodic sequence mod28. When g has even order, mode1 has nonzero coefficient and its eigenvalue is distinct from every even mode. After grouping equal eigenvalues, the sequence is nonzero with at most13 terms. If g has order7, condition first on E choices with A!=0. Then class1 mod7 has nonzero grouped coefficient (all other O factors common and nonzero). Its eigenvalue is distinct from all other classes and nonzero; there are at most7 terms.

A nonzero exponential sum in k distinct nonzero field elements cannot vanish at k consecutive integer indices (invertible Vandermonde after multiplying each coefficient by its initial eigenvalue power). Therefore on a full period of 28 it is nonzero at fraction >=1/k. Conditional on revealed blocks/other choices, the probability of nonzero log is thus at least 1/13-epsilon(n) in even-order case and 1/7-epsilon(n) in order7 case with A!=0. Here epsilon(n)=9/(4n)+(27/2)exp(-n/2352)+2^(-n/6) bounds block failure, TV error, zero-count exceptional case; tends uniformly to0. In order7 case unconditional probability >=1/63-epsilon(n) by the preceding >=1/9 probability for A!=0. Independence of O and E choices is explicit.

At least half the r indices belong to E or O, and a common residue g in the larger group occurs at least r/54 times. This proves P_{d|V}(ell(Q_d)!=0)>=1/63-o(1) uniformly. If E count alone tends to infinity, use it regardless of O for stronger 1/13. If E absent, 1/7.

Low-support probability P(omega(d)<57)<=2^-r sum_(i=0)^min(56,r) binom(r,i) ->0 by coupling each inclusion probability k_i/(k_i+1)>=1/2 with fair Bernoulli. For every other d whose log is nonzero, Q_d!=1 mod59, and section1 forces L_d>=2. Distinct d have disjoint packets. All d|u supply at least one leaf; hence the stated surplus bound. An explicit error is epsilon(max(1,floor(r/54))) plus the binomial tail for r>=54. No external equidistribution hypothesis about primes.

## 4. Verification, status and limitations

Actual local standard-library Python check.py executed twice, byte-identical. Counts: polynomial points 28, recovered coefficients 28, order classes 27, aggregate cases 4, Mobius products 3000, pair separations 15600, positive triples 16464, periodic recursions 2000 (total 37151). Script SHA256 ce203cad6dfce55d2d71a85636e7d8987de57648e37e24ee830b0be017e6f74f; output bf082988044d741ebe834f49bf64878472759167971a07683d7314e55c81c0e5. Finite synthetic arithmetic checks, not actual UPN candidates or proof by finite sampling. The universal steps use elementary group algebra, pair conditioning, exact finite interpolation, and Vandermonde.

Public parent https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 currently lists both R1 and R2 children open, R2 by miracleyacchi-lab already checked. Original problem open in Formal Conjectures. No Lean compilation/kernel/axiom check or official submission in this run. New inequality gives a positive surplus for the mod29-active prime set but leaves primes 1 mod29 uncounted, bounded radical and fixed-e cases, and unrestricted branching. In particular if both mod11 and mod59 screens are used, primes 1 mod145 still remain. No a/e/L/K bound, no closure of H2, no exhaustive source audit. 
