# Binary-side all-rank superlinear charge via sign-selected smooth forms
2026-12-15 JST. Paper-level continuation, not a proof of the official H2 absolute bound or Lean checked closure. The main new point is selecting one of the two signed factors by the direction of its normalized value, even for squarefree indices after removing the exact 1-index factor. This guarantees a nonzero smooth form without any assumption that all signed forests are charged. The Jensen/Matveev aggregation and divisor counting method come from the preceding five-source superlinear-packet-budget report; the binary zero-form removal is new. A high-dyadic selection theorem is included with its exact scope.

## 1. Definitions

Assume an actual single-five unitary perfect balance n=2^a 5^e prod_(p in P)p with distinct ordinary odd primes outside 5. Write a=b u, b=2^t, u odd, t=v2(a). Use the ordinary complete, pairwise disjoint descendant forests of the factors of the binary numerator. For each odd divisor factor M, its forest has abundance F=prod_p(1+1/p), H=sum_p v2(p+1), W=v5(M)+sum_p v5(p+1). Exact cancellation:

    M F = 2^H 5^W.

The sum of the W over pairwise disjoint source factors is at most X, the total binary-to-five charge. For any such collection, prod F < 2, hence sum(F-1)<1. F>=1. These are exact consequences of unique multiplicity-one ordinary supply. The ordinary forests contain no 5, and a pure forest means W=0 including direct source charge.

Let T=tau(u), r=omega(u), c=d/rad(d) for d|u. Define integer Q=max(17,1+2 ceil(log_2 T)), and select the disjoint index classes

    A: c>=Q,
    B: d>1 squarefree, all prime divisors >=Q.

Write N=|A union B|. No bound on the number, exponent, or size of the primes of u. T=1 simply has N=0. For every selected index, x=2^(-(c-1)/2) in A, or x=2^(-(q-1)/2) with q the least prime divisor in B, satisfies x<=1/T and x<=1/256.

## 2. t=1: sign selection for all selected indices

Use the signed factors N_d,T_d of Phi_(2d)(4), with N(k)=2^k-chi(k)2^((k+1)/2)+1, T(k) the opposite sign, for odd k; N_d=prod_{k|d} N(k)^mu(d/k), similarly T_d. The two are coprime integers and their complete ordinary forests are disjoint. Powers of 5 in signed factors are counted directly as charge. We inherit integrality and signed transport from signed-pure-obstruction-20261215, Section 1 (also signed-leaf-budget-20261212).

Put E=phi(d), f_s(y)=1+s y+y^2/2 for s=+/-1, y_k=2^(-(k-1)/2). For 0<y<1, f_s and its inverse lie between 1-y and 1/(1-y); also f_+(y)>=1+y and 1/f_-(y)>1+y.

### A: c>=Q
Normalize both signed factors by 2^E. Each normalized value P is the product over j|rad(d) of f_s(y_(cj))^mu(rad(d)/j); signs opposite at each j. At j=1 one of the leading factors is f_+(x) or 1/f_-(x); the reciprocal of the other leading factor is one of those two as well. The sum of y_(cj) over odd j>=3 is x^3/[2(1-x^2/2)]<x^3. The remaining product and its inverse are >=1-x^3. Hence the leading larger product and the reciprocal of the other product are both >(1+x)(1-x^3)>1. In particular exactly one normalized signed factor is >1. Select it. The sum of all y_(cj) is <2x, bounding P and its inverse between 1-2x and 1/(1-2x).

### B: squarefree d
Put eps=mu(d), E=phi(d). Extract the k=1 factor exactly: N(1)=1, T(1)=5. Thus

    N_d = 2^(E-eps) P_N,
    T_d = 2^(E-eps) 5^eps P_T,

where P_N,P_T contain only the normalized factors for k|d,k>1. Let q be the least prime divisor and x=y_q. At k=q their leading signs are opposite, and the exponent is mu(d/q)=-eps. Every later divisor is odd, coprime to 3 and >q. Among q+2,q+4 at least one is divisible by 3, since q>=17 is prime. Therefore the sum of later increments is <=(3/4)x: the sum over ALL later odd indices is x, and an increment at least x/4 is missing. The leading larger product, and reciprocal of the other product, both exceed (1+x)(1-3x/4)>1. Again exactly one P is >1. Select that signed factor, using its own normalized value P. The total sum of increments is <2x and gives the same two-sided bound. The positive sign is P_N>1 iff chi(q)*eps=1; the sign computation uses mu(d/q)=-eps. No assumption on higher prime gaps.

For either class, write the selected factor as M=A0 P with A0 a rational 2,5-smooth normalization, and sigma=0 for N or 1 for T in B. Then

    S=M F/A0 = 2^z 5^v >1,
    v=W (A), or W-sigma*eps (B).

The strict nonvanishing S!=1 follows from P>1 and F>=1, EVEN IF W=0. Also S<3, |S-1| <= F-1+8x, since 0<P-1<=2x/(1-2x)<=4x. This is the crucial new binary replacement for the odd-source nonvanishing argument. The selected factors for different d are disjoint, even if their direct 5 valuations are nonzero.

## 3. t=0: nonvanishing at every selected index

Here use the entire ordinary binary packet M=Phi_(2d)(2), E=phi(d), f=M/2^E. For A put x0=2^-c, eps=mu(rad(d)). Möbius normalization f=(1+x0)^eps P with the remainder product and inverse between 1-S0 and 1/(1-S0), S0=x0^3/(1-x0^2)<2x0^3. The directions are f>1 when eps=1, f<1 when eps=-1, by (1+x0)(1-S0)>1. When f>1 the rational S=fF=2^(H-E)5^W is >1. When f<1, suppose W=0. Then necessarily H=E, so F=1/f. The same remainder estimate gives

    1/(1-2x0/3)<F<1/(1-x0).

Indeed (1-x0^2)<1-S0 gives the upper inequality; for the lower, (1+x0)(1-S0)>=1+x0-3x0^3, and (1-2x0/3)(1+x0-3x0^3)>1 for x0<=1/8. Consequently every Mersenne leaf exponent h>c, and c is odd>=17. All leaf exponents are odd >=c+2. The ascending path cap beginning at a leaf 2^h-1 is 1/(1-2^(1-h)); the product of all such distinct leaf caps is <=1/(1-2x0/3). Contradiction. Hence W>=1, so S!=1 by 2,5 multiplicative independence. The uniform bounds 1-2x<=f<=1/(1-2x), x as in Section 1, hold by summing increments (the true x0 is smaller).

For B extract f0=(3/2)^eps, eps=mu(d). The remaining normalized factor P=f/f0 contains only k>=q. The sum of the increments is <=2^(1-q)<=2x, so P and its reciprocal obey the same bounds. The rational

    S=2^(H-E+eps)5^W 3^(-eps)=P F

is unequal to 1 since its 3 valuation is nonzero. In both A and B, 1/2<S<3 and |S-1|<=F-1+8x. The use of signed factors at t=1 is essential: simply removing the k=1 factor at b=2 gives a 2,5-smooth core and can yield S=1.

## 4. Common global estimate and explicit elementary variant

Write S=2^z 5^v 3^w; for t=1 w=0 and |v|<=W+1, while for t=0 v=W, w in {-1,0,1}. Since 1/2<S<3, |z|<2+3|v|+2|w| <=3W+7. Set B0=4(W+3), strictly larger than all the absolute exponents. Matveev's rational degree-one product-form lower bound gives

    |S-1| > exp(-3C)(W+3)^(-C),                    (I)

with C=2*10^9 for t=1 and C=10^12 for t=0. Indeed the height parameters for 2,5,3 may be 1,2,2, respectively, and for two bases the coefficient is at most 1.4*30^5*24*2<2*10^9; for three it is at most 1.4*30^6*142*4<10^12. Use exp(-C)(4(W+3))^-C>exp(-3C)(W+3)^-C. Vanishing exponents may be omitted or one-base cases treated directly. The hypothesis S!=1 was proved above, not assumed. Matveev external theorem (Theorem 3 of Bravo-Herrera, Mathematica Bohemica 145 (2020), pp. 19-32): https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf .

For the N selected indices, sum upper bounds and use x<=1/T, N<=T, and exact abundance budget to obtain sum |S-1|<9. By convexity of z->(z+3)^(-C) and sum W<=X,

    exp(-3C) N (X/N+3)^(-C) < 9.

Thus for N>0,

    X > N [ exp(-3)(N/9)^(1/C)-3 ].               (II)

An entirely elementary alternative uses the rational denominator instead of Matveev. For t=1 S>1, the denominator of 2^z5^v is <=5^(W+1): if z<0 then the denominator is numerator/S<=5^max(v,0), else the only possible denominator is at most 5. Therefore |S-1|>=5^(-(W+1)). For t=0 the denominator is <=6*5^(W+1), since 1/2<S<3, |w|<=1 and v>=0; use numerator/S when z<0, else denominator<=3. The integer gap and Jensen yield respectively

    X > N [log_5(N/9)-1] for t=1,
    X > N [log_5(N/54)-1] for t=0.                 (III)

Both are all-size explicit inequalities, meaningful when their RHS is positive. No estimate on the sizes of ordinary primes or heights is used.

## 5. Counting uniformly over all exponent shapes and asymptotic theorem

For each c<Q there are at most 2^r possible radicals, hence |A|>=max(0,T-(Q-1)2^r). Put s=# primes dividing u below Q, s<=pi(Q-1). Then |B|=2^(r-s)-1. In particular

    N >= max(0,T-(Q-1)2^r)+2^max(0,r-pi(Q-1))-1.

If T>=2Q*2^r, then N>=T/2. Otherwise N>=2^(r-s)-1>T/(2Q*2^pi(Q-1))-1. Elementary pi(z)=o(z) and Q=O(log T) imply for each fixed delta>0, N>=T^(1-delta) for all sufficiently large T, uniformly in u. To see effectivity without invoking PNT, for a fixed product D0 of first k primes, pi(z)<=k+(z/D0+1)phi(D0). The ratio phi(D0)/D0 tends to zero since its reciprocal dominates the harmonic partial sum up to the kth prime. Choosing D0 with sufficiently small ratio and then increasing T produces an effective threshold.

Take delta=1/[4(C+1)]. For sufficiently large N, the bracket in (II) is >=(exp(-3)/2)(N/9)^(1/C); multiplying by N, using N>=T^(1-delta), and absorbing the fixed positive coefficient gives

    X >= T^(1+1/(2C))

for all sufficiently large T, where C=2*10^9 for t=1, C=10^12 for t=0. The threshold is enormous but effective. This holds without any fixed a,e,X, radical rank, or odd-prime sizes. Equivalently tau(u)<=max(T0,X^(2C/(2C+1))) for an effective T0. It is a lower bound on transfer, not a bound on X.

## 6. Additional high-dyadic selection, without a cutoff on b

For t>=2, the official H2 permits only t=20,24 or t>=33, so b>=16. For each d>1 let m=b*c; select it if m>=Q and one of the following conditions holds:

 (i) omega(d) even; (ii) d a prime power; (iii) d squarefree;
 (iv) m=2 mod3 or m=1,4 mod5.

Let N_h be the number selected. For all these indices, use the unsigned packet Phi_(2d)(2^b), E=b phi(d), f normalized by 2^E. The same unsigned estimate as Section 3 with x0=2^-m gives 1-2x0<=f<=1/(1-2x0), correct sign of f-1 (sign mu(rad d)), and |S-1|<=F-1+8x0 for S=fF=2^(H-E)5^W. We prove S!=1 as follows. In (i) f>1. In (ii) a pure forest is excluded by the inherited all-size pure-quotient classification (pure-quotient-closure-20261209), because Phi_(2d)(2^b) is an odd quotient at baseline m>=16. For (iii),(iv) if f<1 and the forest is pure, then F=1/f, with 1+x0-3x0^3 <= F <1/(1-x0) by the remainder bound. Here m even>=Q. If the Mersenne leaf p0=2^(m+1)-1 is absent, all leaves have odd exponents >=m+3; path cap gives F<=1/(1-x0/3)<F. Thus p0 must be prime and present. All labels exceed 2^m-1, so neither 3 nor any prime 2 mod3 can be present. Select the smallest child for the path cover. If its first parent is not 2p0-1 (or path stops), its effective multiplier is >=8 since the multiplier is even and 2 mod3. Hence F<=1/[(1-5x0/8)(1-x0/3)]<1+x0-3x0^3 for x0<=1/512. For the strict inequality multiply by the denominator >=1-23x0/24 and use x0/24-23x0^2/24-3x0^3>0. Both p0 and 2p0-1 must therefore be prime.

If m=2 mod3 or 4 mod5, m+1 is composite, so p0 is composite. If m=1 mod5, then as m even, m=6 mod10; the parent 2^(m+2)-3 is divisible by 11 and >11. In case (iii), m=b is a power of 2: t odd implies m=2 mod3; t even implies m=1 or4 mod5. Thus all (iii),(iv) are excluded if pure. This proves the promised nonvanishing, not a claim all nonsquarefree high-dyadic packets have positive charge.

Apply Section 4 with C=2*10^9, N=N_h and x0<=1/T. The result (II),(III) holds with N_h in place of N (in (III) the weaker log_5(N_h/54) bound suffices because S may be <1). In particular if b>=Q, all squarefree d>1 and all prime-power d are selected; N_h>=2^omega(u)-1 and N_h>=Omega(u). If additionally u is squarefree or an odd prime power, N_h=T-1, yielding the analogous asymptotic superlinear bound. For arbitrary b and multiplicities, N_h is the exact count above; NO uniform asymptotic in the full T for high dyadic t is claimed. This is a genuine mixed-parameter all-size inequality, not an absolute bound on a.

## 7. Limits and sources

These binary inequalities complement, rather than reproduce, the prior five-source superlinear packet estimates. The residual case with arbitrarily large X still exists at the level of the inequalities; a prime u has T=2 independently of its size. No uniform absolute a or X upper bound, no official H2 closure, no Lean check, no exhaustive novelty claim. The high-dyadic clause uses the inherited pure-quotient theorem at paper level.

- Official exact H2 reviewed live: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Preceding signed-factor proof: https://github.com/miracleyacchi-lab/open-math-research/tree/5e9740ba576ebe85bcb40535e2901589c8a1a7c9/Erdos1052/Reports/signed-pure-obstruction-20261215
- Five-source aggregate method: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/superlinear-packet-budget-20261215/PROOF.md (remote and local proof consulted)
- Pure quotient theorem: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/pure-quotient-closure-20261209/PROOF.md
- Matveev theorem citation in Section 4.

Verification: check.py was run twice with byte-identical logs: 59 signed and 59 odd normalizations, 197 exact rational tail checks, 297 high-dyadic congruences, 340 divisor-count cases, 460 rational denominator controls. The tests check arithmetic instances and do not substitute for the universal proof.
