# Second cancellation in shifted square-class dependent crystal collisions

2026-12-17 JST. Partial paper proof, not a proof of the full conjecture and not Lean verified. Uses the previously established Vieta classification and the norm bound in ../2026-12-17-shift-squareclass-norm/PROOF.md (commit 189c6d69ebb37cbc7c8c296c83ea77703682703a). The proof below does not require the earlier numerical exclusion of i>=11. The two attached exact computations were run in the local container in this turn. No official submission, novelty claim, or exhaustive literature audit.

Sources: Abrate et al., The Biharmonic Mean, https://arxiv.org/abs/1601.03081 ; the problem registry https://thsis.org/problems/arxiv-1601-03081-unique-crystal-components ; Alekseyev, On the intersections of Fibonacci, Pell, and Lucas numbers, https://arxiv.org/abs/1002.1679 ; Bennett, On the number of solutions of simultaneous Pell equations, https://personal.math.ubc.ca/~bennett/paper10.pdf . The last two treat related simultaneous Pell/Lucas problems but do not directly establish a uniform exclusion of the present varying parameters. The preceding Friedland-inspired integer Kronecker determinant is the analytic input; no direct application of an arithmetic tensor geometry comparison theorem is asserted.

## 1. Setup and prior input

Define t_0(x)=0,t_1(x)=1,t_(m+1)(x)=(x-2)t_m(x)-t_(m-1)(x)+1, K_m(x)=2t_m(x)-1, N_m(x)=x*K_m(x)*(K_m(x)+1), P_m=N_m-1. A distinct crystal collision other than the isolated unique crystal 35 is represented by p>q>=4, j>i>=2, N=n+1=N_i(p)=N_j(q), k=K_i(p), l=K_j(q). The two component differences A,B obey

 A^2=(p-4)N+p^2(k+1)+4, B^2=(q-4)N+q^2(l+1)+4.

For sections 2--4 assume q>=5 and p-4=d*r^2, q-4=d*s^2 with d positive squarefree, r>s>=1. The preceding norm theorem establishes

 N < 11664*p^12*q^9/d^8. (1)

It relies only on pq nonsquare, which follows from (r0 X-s0 Y)(r0 X+s0 Y)=r0^2-s0^2 when p=d0*r0^2,q=d0*s0^2, X=2k+1,Y=2l+1: the positive integer first factor and the second factor >r0^2 contradict the right side. Its other input is, for x=p,q with E_x=A,B respectively, V=sqrt(N),

 |E_x-sqrt(x-4)V-x^(3/2)/(2sqrt(x-4))| < x^2/(2sqrt(x-4)V). (2)

For completeness, x^2*(m_x+1)=x^(3/2)V+x^2/2+delta with 0<delta<x^(5/2)/(8V), by rationalizing the exact solution of x*m_x*(m_x+1)=N. Subtract the square of the approximation in (2) from E_x^2. The result is x^2/2+4+delta-x^3/(4(x-4)), of absolute value <x^2 since x>=5 and N>2p^3>=2x^3. Division by the sum of the positive square roots proves (2). The elementary growth bounds used below are (x-3)^(m-1)<=t_m(x)<=x^(m-1) and 2x(x-3)^(2m-2)<=N_m(x)<4x^(2m-1) for m>=2.

## 2. Second cancellation and a new parameter lower bound

Theorem: if i>=4, p>=16, q>=36 in this dependent branch, then p>d*q^2/25.

Define

 phi(x)=x^(3/2)/(2(x-4))-(x+2)/(2sqrt(x-4)).

Normalize (2): E_x/sqrt(x-4)=V+(x+2)/(2sqrt(x-4))+phi(x)+rho_x, where |rho_x|<x^2/(2(x-4)V)<=(5/2)x/V. Write z=4/x and a_n=binom(2n,n)/4^n. The convergent binomial expansion gives

 phi(x)=sqrt(x)/2 * [1/(1-z)-(1+z/2)/(1-z)^(1/2)]
       =3/x^(3/2) + (1/2) sum_(n>=3) c_n*4^n*x^(1/2-n),
 c_n=1-a_n-a_(n-1)/2, 0<c_n<1 for n>=2.

Indeed c_1=0,c_2=3/8 and a_n decreases; c_3=1/2, so the next term is 16/x^(5/2). Each summand decreases strictly with x. Consequently phi(q)-phi(p)>=(3*(q^(-3/2)-p^(-3/2)))>=(9/2)*(p-q)/p^(5/2). Also phi(q)<=(3+32/(q-4))/q^(3/2), by summing the remaining geometric series. If q>=36, this is <=4/q^(3/2).

If i>=4,p>=16, then V>=sqrt(2p)(p-3)^3>p^(7/2)/2 (already p-3>=3p/4 and 2*(3/4)^6>1/4). Thus |rho_p|+|rho_q|<10/p^(5/2). Since p-q=d(r^2-s^2)>=3, the quantity phi(p)-phi(q)+rho_p-rho_q is strictly negative.

The integer

 L=s*A-r*B-[s(p+2)-r(q+2)]/2

is well-defined since s(p+2)-r(q+2)=(r-s)(d*r*s-6) is even: r*s*(r-s) is even. Leading V terms cancel and the normalized expansions give

 L=sqrt(d)*r*s*(phi(p)-phi(q)+rho_p-rho_q)<0.

For q>=36, its absolute value is strictly less than sqrt(d)*r*s*(4/q^(3/2)+10/p^(5/2)) <5*sqrt(p/d)/q, using sqrt(d)*r*s<sqrt(p*q/d). Since |L|>=1 this proves p>d*q^2/25. In particular, unlike the first cancellation determinant alone, this gives a lower bound on the scale of p relative to q. It is valid for every i>=4 with the indicated numerical thresholds.

## 3. Absolute reduction to i<=8

For p>=128 and i>=9, growth and Bernoulli give N>=2p(p-3)^16>=2p^17*(1-48/p)>p^17. For i>=10 the same reasoning gives N>p^19. If p>=128 and q<36, (1) therefore implies p^5<11664*35^9<4000^5. Thus p<14000 in this case, including p<128 trivially.

Suppose i>=10,p>=128,q>=36. Combining N>p^19 with (1) gives p^7<11664*q^9/d^8. By section 2, q^2<25p/d, hence p^5<11664^2*25^9/d^25<=11664^2*25^9<14000^5. Every potential collision with i>=10 thus has p<14000.

Now suppose i=9,p>=14000; then q>=36. By (1), p^5<11664*q^9/d^8, so p>d*q^2/25 implies d^13*q<11664*25^5. Because q>=36 and 36*6^13>11664*25^5, d<=5; the squarefree possibilities are 1,2,3,5.

If j<=16, N>p^17>d^17*q^34/25^17 while N<4q^31. Thus d^17*q^3<4*25^17<133000000^3. If j>=17 and q>=192, N>=2q(q-3)^32>=q^33 by Bernoulli. Combining N<4p^17 with p^5<11664*q^9/d^8 gives d^136*q^12<4^5*11664^17<1030000^12. For q<192 the latter numerical cap on q is automatic. In either case q<133000000. This is a finite range even for the previously uncovered i=9 branch; p has the exact upper bound p^5*d^8<11664*q^9.

Executed verify.py in the local container. For p<14000, find the unique squarefree split p-4=d*r^2, enumerate all 1<=s<r, use the strict norm bound to cap both recurrence sequences, and compare all i>=9,j>i. For p>=14000 the only possible i>=9 is i=9; enumerate d in {1,2,3,5}, q=4+d*s^2<133000000, q>=36. Enforce d^13*q<11664*25^5 and the proven lower and upper p bounds. These yield an exact interval of r>s with p=4+d*r^2. Enumerate all j>=10 with N_j(q) at most the maximum N_9(p) in that interval, and binary search the increasing N_9(4+d*r^2). The extra j-dependent q filters are proved above. Integer roots use exact comparisons. All candidates are included, no arbitrary size cutoff.

Actual output:
 exact constants PASS
 small p {'p_values': 13995, 'shift_pairs': 34584, 'first_rows': 33582, 'second_comparisons': 15552}
 large p {'q_values': 31488, 'nonempty_p_intervals': 14299, 'index_pairs_in_range': 11103, 'binary_evaluations': 227283}
 ALL PASS seconds 0.832

The dependent shifted-square-class branch therefore satisfies i<=8, including all large-index cases without using the previous i<=10 finite scan.

## 4. Complete exclusion in a growing-ratio region

For any fixed integer B>=2, the hypotheses i>=4 and p<=B*q imply q<25B: when q>=36, p>d*q^2/25 and p<=B*q force d*q<25B; when q<36 this cap is automatic. Thus p<=B*q<25B^2. Use (1) to cap both recurrences exactly. The attached scan_ratio.py loops over every q=5,...,25B-1, finds its squarefree split q-4=d*s^2, and enumerates every p=4+d*r^2 with r>s and p<=B*q. For q>=36 it may reject only by the proven d*q<25B and 25p>d*q^2. Exact two-pointer sequence intersection starts at i=4,j=5 and stops only on exceeding the norm cap. Actual run with B=1000:
 {'B': 1000, 'q_values': 24995, 'parameter_pairs': 200055, 'comparisons': 3247011, 'hits': 0}
 PASS seconds 2.41
Thus every dependent collision with i>=4 requires p>1000q. These are proven complete finite domains, not ordinary cutoff experiments. The code also works for other specified finite ratios, but no result for a larger B is claimed without execution.

## 5. Unrestricted mixed-gcd constraints

Here drop the square-class assumption entirely. For any collision p>q>=4, let c_1=gcd(p,q-4),c_2=gcd(q,p-4). Since p|N, q congruent 4 modulo c_1, and N_j(x) is an integer polynomial, c_1 divides N_j(4). The analogous argument gives c_2|N_i(4). At x=4, t_m(4)=m(m+1)/2, so
 c_1 | 4*j*(j+1)*(j*(j+1)-1),
 c_2 | 4*i*(i+1)*(i*(i+1)-1).
In particular c_1<8j^4, c_2<4j^4. These congruences apply equally when the three discriminant square classes are independent. Let d0=gcd(p,q),d4=gcd(p-4,q-4). Then gcd(p(p-4),q(q-4)) divides d0*d4*c_1*c_2 by prime valuations; on odd parts equality holds, since an odd prime cannot divide both p and p-4, or both q and q-4. Using the preceding general parameter-gcd paper lemmas d0<sqrt(p)*j,d4<16j^4, we obtain gcd(p(p-4),q(q-4))<512 sqrt(p) j^13 for q>=5. If one additionally uses the prior explicit logarithmic-form bound j<10^17(log p)^3, this is <10^224 sqrt(p)(log p)^39. The elementary mixed-gcd divisibilities require none of those prior analytic bounds. In particular a cross gcd >=p^epsilon for any fixed epsilon>0 yields effective boundedness of p when q>=5, conditional only on the already established index bound. No absolute bound on the parameters or common discriminant gcd follows in all cases.

## 6. Remaining gap and scope

The new analytic proof and exact scans concern shifted square-class dependence, not the generic independent branch. For q>=5 with independent shifts, the rational cancellation in L is unavailable. In particular the earlier integer Kronecker norm approach does not give a uniform decreasing determinant merely by adjoining both shift radicals: in embeddings where their signs differ the leading sqrt(N) terms do not cancel. No arithmetic tensor geometry theorem supplying the missing rational rank or divisibility obstruction has been proved applicable. The mixed-gcd conditions are unconditional necessary conditions but not contradictions. The remaining dependent cases i<=3, and i=4..8 with p>1000q, plus q=4 and the independent branch, are not resolved by this packet. No full proof, formal certification, official submission, or comprehensive prior-art audit.
