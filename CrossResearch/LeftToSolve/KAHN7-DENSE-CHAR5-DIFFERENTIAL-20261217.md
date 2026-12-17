# Kahn: differential reduction, all-prime dense rows at n=p,p+1, and order seven in characteristic five with a dense row

2026-12-17 JST. Paper proof, conditional only on the already recorded lower-order paper proofs where explicitly indicated. No Lean verification, no historical priority claim, no full arbitrary-order solution. This closes the dense-row characteristic-five branch left open in KAHN7-DENSE-CHAR7-20261217.md. The no-dense-row order-seven branches remain open.

## 1. Definitions and dependencies

For independent homogeneous linear forms L_1,...,L_n in n variables over F, put P=prod L_i, Q_i=prod_{k!=i} L_k in the ordinary polynomial ring S. Write I_r=(x_1^r,...,x_n^r), R=S/I_3 and B=S/I_2. Bars or explicit ring names indicate the quotients. For odd characteristic, the Kahn doubled-column statement is equivalent to P!=0 in R because a bounded coefficient multiplied by prod e_j! is the corresponding permanent.

Existing sources in this repository:
- KAHN6-ALL-FIELDS-20261217.md (blob 2f5864fee45a75c3c05cdf12cdad45efbc2adcf4): six-form theorem over every field, on paper.
- KAHN7-DENSE-CHAR7-20261217.md (blob 74c9a771b0aa42efc0328c9c79d6d1fe93019dfa): row support <=2 exclusion for a minimal counterexample, and dense-row characteristic-seven proof.
- KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md (blob b044f3e72b28e796707161b39a0579711e793de0): all-odd-prime pair theorem and multiplication-kernel formula. The only pair theorem used below is its p=m=5 case: for L=sum x_j in five variables, char 5, L^4 M^4=0 iff at least four ratios of M to L are equal.
- R.M. Wilson, A Diagonal Form for the Incidence Matrices of t-Subsets vs. k-Subsets, European J. Combin. 11 (1990), 609-615, Theorem 1, DOI 10.1016/S0195-6698(13)80046-7. Rank for inclusion t-subsets -> v-subsets of an N-set (t<=min(v,N-v)) is the sum of C(N,i)-C(N,i-1) over i=0..t with binom(v-i,t-i) nonzero mod p. Multiplication by L^k in B with all-ones L is k! times this incidence matrix. The earlier cube-kernel proof embeds R into the swap-invariant part of B on twice as many variables.

Original conjecture: https://www.openproblemgarden.org/op/the_permanent_conjecture ; official reduced step https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2. The public 2026-12-14 characteristic-zero claim (https://itsdavis.com/solved-conjectures/results/saxton-yu/) is not an externally refereed or Lean-checked result and does not cover positive characteristic. The arguments here do not use that claim. A targeted literature search did not establish novelty of the elementary differential observation or the order-seven branch; novelty remains unverified.

## 2. Differential obstruction in every dimension

If P belongs to I_3, each ordinary partial derivative belongs to I_2. But grad P = A^T (Q_1,...,Q_n)^T, with A invertible. Hence each Q_i belongs to I_2. This is an ordinary polynomial derivative, not an ill-defined derivation of R.

More precisely, if v_i is the dual vector to row L_i (L_j(v_i)=delta_ij), then D_{v_i}P=Q_i and D_{v_i}Q_i=0 as ordinary polynomials. For any H with Q_i-H in I_3, it follows that D_{v_i}H belongs to I_2. This second fact is critical below.

The same statements hold for n independent forms in m>=n variables by a left inverse of A^T and a choice of dual vector; the remainder of this note uses a square matrix.

## 3. Dense-row theorem at n=p and n=p+1 (any odd prime)

Assume P=0 in R, one row L is fully supported, and its complementary product Q!=0 in R (as follows from the preceding-order theorem, when available). Rescale variables to make L=sum x_i. The previous power-kernel theorem gives Q=L^(p-1)N, deg N=n-p, for n>=p. If n<p, multiplication by L is injective in degree n-1, so Q=0 already.

At n=p, N=c, and the squarefree coefficient on any p-1 distinct variables in Q is c(p-1)!, nonzero for c!=0. Section 2 says it is zero. Contradiction.

At n=p+1, N is linear. Section 2 implies L^(p-1)N=0 in B. Wilson's formula for t=1,v=p,N=p+1 gives rank p, and the kernel is exactly span(L) since L^p=0 and L is nonzero. Thus N=cL even as an ordinary linear form, giving Q=0 in R. Contradiction.

This supplies a short uniform proof of the previous p=5,7 dense-row branches and extends to arbitrary odd primes, conditional on the smaller order. It does not exclude a counterexample with no dense row.

## 4. Diagonal multiplier reduction at n=p+2, all odd primes

Under the same hypotheses with n=p+2, Q=L^(p-1)N in R with N quadratic. Let v be the dual vector to L. Then L(v)=1, every other row evaluates to zero at v, and D_v Q=0 in S. By section 2,

    L^(p-2)(-N + L D_v N)=0 in B.

Wilson's formula for t=2,v_degree=p,N=p+2 gives nullity 1: the only zero binomial is binom(p,2) mod p, while binom(p-1,1) and binom(p-2,0) are nonzero. Multiplication by L^(p-2) has kernel span(L^2), since L^p=0 and L^2!=0 in B. Consequently the squarefree image of N lies in L B_1. Lifting that linear factor to S and absorbing its product with L (annihilated by L^(p-1) in R), we may take

    Q=L^(p-1)D in R,    D=sum_j d_j x_j^2 !=0.

Apply D_v to this new representative and reduce modulo I_2 again: D is zero in B, so L^(p-1) D_v D=0 in B. For t=1,v_degree=p,N=p+2, Wilson gives kernel span(L) as before. Thus

    d_j v_j = c for all j,    for some c in F.

These are field-general necessary conditions at n=p+2. No assumption of algebraic closure is needed here. For p=5 the next two sections finish the dense-row branch.

## 5. Exact diagonal pair-kernel theorem for seven variables in characteristic five

Let char F=5, L=sum_{j=1}^7 x_j, M=sum a_j x_j nonproportional to L, D=sum d_j x_j^2. Let h be the largest multiplicity of an a_j. Then

    L^4 M^4 D=0 in R_7

has the following exact conditions:
- h<=3: D=0.
- h=4: writing M=aL+U with a the repeated value, T=supp U of size 3 and U=sum_{j in T} b_j x_j, D is supported in T and sum_{j in T} d_j/b_j^2=0.
- h=5: D is supported in the two exceptional coordinates T.
- h=6: every D is allowed.
The same last conclusion is automatic for proportional M.

All proofs use ordinary field operations and tensor decomposition by disjoint sets of variables, not enumeration over F5.

Two elementary observations in char5: if C is fully supported in at least 4 variables, C^4 times a diagonal quadratic is zero iff that quadratic is zero. Indeed scale C to all-ones; restricting to every 3-subset gives the top-degree coefficient 6(d_i+d_j+d_k)=0 after scaling d's. Comparing triples shows all d equal, then 3d=0. For exactly 3 variables the condition is just the sum of the three scaled d's zero. Also if C is fully supported in at least 3 variables, ker(C^4:R_1->R_5)=F C. Restrict to any triple, scale to all-ones; the coefficients at exponents (2,2,1) of C^4 V give (nonzero factor) 2(v_i+v_j+v_k)-v_l for each choice of the index l of exponent 1, forcing the three coefficients equal. The converse follows from C^5=0.

Shift M by aL without changing L^4 M^4 because L^5=0. If S is a maximal equal-ratio group, T its complement, write L=A+C, A=sum_S x, C=sum_T x, and U=M-aL fully supported on T. Also D=D_S+D_T. The tensor grading on R_S tensor R_T permits comparison by S-degree.

h=4 or 5: U^4!=0 (|T|>=2). S-degree 6 of L^4 U^4 D is A^4 D_S tensor U^4, so D_S=0 by the first observation. S-degree 4 then gives U^4 D_T=0. For |T|=2 degree 6 exceeds capacity 4; for |T|=3 use the scaled triple sum in the first observation. These conditions suffice as well. h=6: U^4=0.

h=3: S has 3 and T has 4 coordinates. S-degree 5 is 4 A^3 D_S tensor C U^4, since D_T cannot contribute at S-degree 5. C U^4!=0 by the second observation: U is not proportional to C as no other group has size 4. Thus A^3 D_S=0. Coefficients of degree 5 with exponents (2,2,1) are 3(d_i+d_j), so all pair sums vanish, hence D_S=0. S-degree 4 now gives U^4 D_T=0, forcing D_T=0 by the first observation.

h=2: take a double group S and |T|=5. The earlier five-variable pair theorem implies C^4 U^4!=0 since every ratio on T occurs at most twice. S-degree 2 reads
    D_S tensor C^4 U^4 + 6 A^2 tensor C^2 U^4 D_T = 0.
Project the degree-two S-space onto its quotient by F A^2. The first tensor's second factor is nonzero, so D_S is proportional to A^2. But D_S has no mixed term and A^2 has nonzero mixed coefficient 2, hence D_S=0. S-degree 4 gives U^4 D_T=0 and thus D_T=0. This same S-degree-two argument works in six variables for a double group S and four-variable complement T if C^4 U^4!=0.

h=1: all seven ratios distinct. Fix any target coordinate k. Among the six ratios other than a_k there exist four whose doubled elementary symmetric e_4 is nonzero (e_4 of eight labelled values, two copies of each of four ratios). Proof: if every four-set gave zero, fix any three of the six. The e_4 of these three doubled plus a fourth doubled is a polynomial of degree <=2 in that fourth ratio. It has three distinct roots, so its degree-two coefficient, the e_2 of the three doubled ratios, must vanish. Fix two of the six and vary the third among four distinct values. That e_2 is a polynomial of degree 2 with leading coefficient 1, impossible. Let T be the chosen four coordinates and i,j the remaining two other than k. Under the cube-algebra homomorphism x_j -> t x_i, where t=(a_k-a_i)/(a_j-a_k), the merged coefficient of L is 1+t!=0 and its new ratio of M to L is a_k. Normalize this variable by its coefficient of L. The image has a double group S consisting of k and the merged coordinate, with complement T. On T the top coefficient of C^4 U^4 is a nonzero scalar times e_4 of the four doubled original ratios, by bounded multinomial expansion. Shifting ratios by a_k does not change C^4 U^4 (C^5=0). Thus C^4 U^4!=0. The six-variable version of the S-degree-two argument in the h=2 case forces the two diagonal coefficients on S to vanish. In particular d_k=0 (its variable was not changed). As k was arbitrary, D=0. This completes the classification over every field of characteristic five.

## 6. Close the seven-form dense-row characteristic-five branch

Assume seven independent rows L,M_1,...,M_6 in seven variables, with L fully supported, have zero product in R. By the six-form theorem, Q=prod M_i!=0. We can extend to an algebraic closure, preserving coefficient vanishing and independence. By section 4 write Q=L^4 D where D nonzero diagonal, J=supp D, k=|J|, and d_j v_j=c for all j with v the dual vector to L.

For each M_i, M_i^5=0 implies L^4 M_i^4 D=0, since M_i divides Q. Section 5 gives M_i=a_i L+u_i with nonzero u_i of support size 1,2 or 3. If support size 2 or 3, then J is contained in that support; if size 3, also sum_{j in supp u_i} d_j/(u_{i,j})^2=0. The forms L,u_1,...,u_6 are independent. Further,

    0=L^4 Q=L^4 prod_i u_i                      (*)

because L^5=0. This is an additional identity, not a cancellation of L. A useful elementary fact: for any bounded monomial T in q variables of degree e, (sum x)^4 T!=0 if 2q-e>=4, since there is a bounded increment of degree 4 and its multinomial coefficient is nonzero mod5.

If all u_i are singletons, their supports are distinct by independence. Then (*) contradicts that elementary fact (q=7,e=6). In particular this rules out k>=4. Otherwise k<=3, and some coordinate is outside J, so the relation d_j v_j=c forces c=0, and v_j=0 for all j in J. Since M_i(v)=0 and L(v)=1, we have a_i=-u_i(v). Any u_i supported within J therefore has a_i=0 and is an actual row.

Actual rows of support 1 or 2 are impossible by the previous general sparse-row elimination (using the six-form theorem). Brief proof: support 1 follows by restricting all other rows to that variable zero and taking its linear coefficient; restrictions independent. For support 2, scale row to x+y, complementary product Q'. If (x+y)Q'=0, its x,y-degree 0 and 1 parts vanish by injectivity, and degree 2 part is C(x^2-xy+y^2), from multiplication into degree 3. Specializing y=t x kills all higher degrees and kills Q' at the two distinct roots of t^2-t+1 (over the algebraic closure in char5). At each root the six restricted forms would have to be dependent, so the kernel line F(y-tx) lies in their original span. The two lines span x,y and hence contain the deleted row, contradiction.

We now exhaust k=1,2,3:

k=1: write J={j}. Support-three residuals are impossible since their diagonal condition would be d_j/u_{i,j}^2=0. Each residual is either a singleton outside J (a singleton within J would be an actual support-one row), or a two-coordinate form with one coordinate j and the other outside J. Normalize u_i to x_{r_i}+b_i x_j with r_i outside J. Each r_i occurs at most twice, because forms in span(x_{r_i},x_j) are independent. On setting x_j=0, (*) becomes (sum of the six outside variables)^4 times a bounded monomial of degree 6, nonzero by the elementary fact. Contradiction.

k=2: J has two coordinates. Residuals supported entirely on J would be actual support <=2 rows and are excluded. Every residual is thus x_{r_i}+l_i (after rescaling), with r_i outside J and l_i a linear form on J, possibly zero. This follows because a nonsingleton contains J and has support <=3. Each r occurs at most three times by independence in the three-dimensional span of J and x_r; two distinct indices cannot each occur three times since the six residuals would then belong to a four-dimensional coordinate space. If every r occurs at most twice, setting the J variables zero in (*) gives a bounded monomial of degree 6 in five variables times the fourth power of their sum; remaining capacity is 4, contradiction.

Otherwise exactly one index r occurs three times; all others have counts <=2. Write its three factors as x_r+l_1,x_r+l_2,x_r+l_3. Their product in the cube ring is
    x_r^2 e_1(l) + x_r e_2(l) + e_3(l)
because x_r^3=0. Let T be the product of the three outside-coordinate terms of the other three factors (a bounded degree-three monomial not involving r). The J-degree-one component of (*) is e_1(l) tensor (sum_out x)^4 x_r^2 T. The second factor is nonzero (bounded monomial degree 5 in five variables, remaining capacity 5). Thus e_1(l)=0. Now J-degree two of (*) is e_2(l) tensor (sum_out x)^4 x_r T, with nonzero second factor (remaining capacity 6). Hence e_2(l)=0 as an ordinary quadratic (no cubes in degree 2). With l_3=-l_1-l_2, this gives l_1^2+l_1l_2+l_2^2=0. Over the algebraic closure it factors into two linear factors; since the ordinary polynomial ring on J is a domain, l_1,l_2 are proportional (or both zero). The three u_i then lie in a space of dimension <=2, contradicting independence.

k=3: every nonsingleton residual has support exactly J, hence is an actual row, and every singleton is outside J. Let r be the number of nonsingletons. Independence gives r<=3, and there are at most four singleton residuals, hence r>=2. The r forms on J have nonzero product in R_J by the known smaller-order theorem, and the 6-r singleton factors outside J have distinct supports. In (*) the lowest J-degree r component is the product of these r forms tensor the outside monomial times (sum_out x)^4. Both factors nonzero: outside has four variables and remaining capacity 8-(6-r)=2+r>=4. Contradiction.

All cases contradicted. Hence the seven-form characteristic-five statement holds whenever a fully supported row exists in an invertible seven-column minor (over arbitrary ambient dimension reduce to that minor). In particular ALL characteristics of the order-seven dense-row branch now follow from the prior six-form theorem and the present arguments: char2,3 by Frobenius, char0 or p>=11 by injection, p=7 by section 3, p=5 by section 6. This does not close the order-seven theorem without a dense row.

## 7. Audit and next work

Exact coefficient matrix enumeration over F5 (all 330 nondecreasing seven-tuples, including five proportional tuples) was run independently before the proof. It found rank 7 for h<=3, rank 5 for h=4,5, rank 0 for h=6,7. This motivated, but is not a substitute for, the all-field proof in section 5. A reproducible exact prime-field and extension-field regression is separate if uploaded. No extrapolation of finite-field samples is used in the proof. Lean/lake unavailable in the execution environment; this is a paper proof, not kernel verification. No LTS submission. No modification of prior results.

Next priorities: (i) rule out no-dense-row seven-form matrices over char5,7 and larger primes; (ii) apply the differential diagonal reduction at n=p+2 to general p, classifying the pair action on diagonal quadratics (the special p=5 support bound is not yet proved in general); (iii) independently audit and formalize the above. No claim of complete Kahn proof or historical priority.
