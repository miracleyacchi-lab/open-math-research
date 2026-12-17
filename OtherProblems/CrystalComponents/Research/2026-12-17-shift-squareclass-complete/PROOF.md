# Complete exclusion of the shifted-dependent square-class branch

2026-12-17 JST. Unconditional paper proof relative to the standard Vieta classification, with explicit finite dependencies executed in this packet. Not a proof of the full crystal conjecture; no Lean certification or official submission, no exhaustive priority audit. Original: Abrate, Barbero, Cerruti, Murru, The Biharmonic Mean, https://arxiv.org/abs/1601.03081 . Target: https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique . The earlier norm bound is in ../2026-12-17-shift-squareclass-norm/PROOF.md (189c6d69ebb37cbc7c8c296c83ea77703682703a), and the previous second-cancellation proof in ../2026-12-17-second-cancellation/PROOF.md (c335f9755266d60afd51d17146299b16509bf03a). We independently rederive the norm bound used here. In particular, this packet does not assume the preceding finite exclusions i>=9 or i>=11, the four-prime exclusion, or cross-discriminant exclusions. No direct application of an arithmetic tensor geometry comparison theorem is asserted. The method is a polynomial-part calculation at infinity followed by an integral lattice obstruction, inspired by the earlier exact eliminations and Runge-type polynomial approximations.

## 1. Exact statement and definitions

For x>=4 let t_0(x)=0,t_1(x)=1,t_(m+1)(x)=(x-2)t_m(x)-t_(m-1)(x)+1; K_m(x)=2t_m(x)-1, N_m(x)=x*K_m(x)*(K_m(x)+1), P_m=N_m-1. The standard Vieta classification represents any nontrivial crystal collision (excluding the isolated crystal 35, which has unique components) by p>q>=4, j>i>=2 and N=n+1=N_i(p)=N_j(q). The sum of components in the x-row equals 2x*t_m(x), and the absolute component difference E satisfies E^2=(2x*t_m(x))^2-4(N-1). The difference recurrence gives strict monotonicity of N_m(x) in x>=4 and m>=1 (strict in x also at m=1). For m>=2,
 (x-3)^(m-1)<=t_m(x)<=x^(m-1),
 2x(x-3)^(2m-2)<=N_m(x)<4x^(2m-1).
These inequalities follow from induction in the recurrence using t_(m-1)<=t_m and t_m>=1. For p>=5, N_i(p)>=N_2(p)=p(2p-3)(2p-2)>2p^3.

**Theorem.** For all integers p>q>=5, j>i>=2, if (p-4)(q-4) is a square then P_i(p) != P_j(q).

Assume a collision in this branch. Write p-4=d*r^2, q-4=d*s^2, with d positive squarefree, r>s>=1. The theorem will follow from a uniform index cap when p>=128 and a new elementary polynomial-part identity giving finite ranges in r,s without any bound on the parameters in advance.

## 2. Recertification of the norm bound and a uniform index cap

Put k=K_i(p), l=K_j(q), X=2k+1,Y=2l+1, V=sqrt(N). The equality gives p X^2-q Y^2=p-q. In particular pq is not a square: otherwise p=d0*r0^2,q=d0*s0^2, r0>s0>=1, so (r0 X-s0 Y)(r0 X+s0 Y)=r0^2-s0^2. The first factor is a positive integer, the second >r0^2 because X>=4p-5>r0. Contradiction.

Let E_x be the component difference at x=p or q and k_x=k or l. Then E_x^2=(x-4)N+x^2(k_x+1)+4. By rationalizing the exact formula k_x+1=(1+sqrt(1+4N/x))/2, we get x^2(k_x+1)=x^(3/2)V+x^2/2+delta_x, where 0<delta_x<x^(5/2)/(8V). Therefore, setting c_x=x^(3/2)/(2sqrt(x-4)),
 E_x^2-(sqrt(x-4)V+c_x)^2=x^2/2+4+delta_x-x^3/(4(x-4)).
The right side has absolute value <x^2: use x>=5, x-4>=x/5, V>sqrt(2)p^(3/2)>=sqrt(2)x^(3/2) and delta_x<x/(8sqrt(2)). The sum of the two positive square roots exceeds 2sqrt(x-4)V. Hence
 |E_x-sqrt(x-4)V-c_x|<x^2/(2sqrt(x-4)V).

Let A=E_p,B=E_q, W=2*d*r*s*(s*A-r*B), alpha=s^2*p*sqrt(d*p), beta=r^2*q*sqrt(d*q). Then W is an integer and
 |epsilon|=|W-alpha+beta|<(alpha*sqrt(p)+beta*sqrt(q))/V.
The norm determinant F=(W^2-alpha^2-beta^2)^2-4alpha^2 beta^2 is a nonzero integer: alpha*beta is irrational since pq is nonsquare. Since d|W and d divides alpha^2 and beta^2, d^2|F. Also beta/alpha<=5sqrt(q/p), alpha/beta<=5sqrt(p/q). Hence |epsilon|<min(alpha,beta) using V>sqrt(2)p^(3/2), p>q>=5. The other three factors epsilon+2alpha, epsilon-2beta, epsilon+2(alpha-beta) are bounded in absolute value by 3alpha,3beta,3(alpha+beta). Thus d^2<=|F|<27alpha*beta*(alpha+beta)|epsilon|. Substitute alpha<p^(3/2)q/sqrt(d), beta<p q^(3/2)/sqrt(d), alpha+beta<2p^(3/2)q/sqrt(d), |epsilon|<2p^2q/(sqrt(d)V) to obtain

 N < 11664*p^12*q^9/d^8.                           (1)

If p>=128 and i>=12, Bernoulli's inequality yields N>=2p(p-3)^22>=2p^21*p*(p-66)>=2*128*62*p^21>11664*p^21, contradicting (1). Thus p>=128 implies i<=11. For p<128 (1) alone gives a complete finite search in both indices. The proof below uses this weaker index cap, not a previously asserted exclusion based on numerical searches.

## 3. Exact polynomial-part identity

For any x=4+y>=5 set z=sqrt(x/y), lambda=(x-2+sqrt(x(x-4)))/2>1. Let C_0=2,C_1=x-2,C_(m+1)=(x-2)C_m-C_(m-1). Define the polynomial B_m(x)=1+sum_(h=1)^m C_h(x). Thus B_m is an integer polynomial and B_m(4)=2m+1. Since C_h=lambda^h+lambda^(-h), summing the geometric series gives
 sqrt(y)*B_m(x)=lambda^(m+1/2)-lambda^(-m-1/2).
The initial values and recurrence also give
 sqrt(x)*(y*t_m(x)+1)=lambda^(m+1/2)+lambda^(-m-1/2).
(The two sides satisfy the same homogeneous recurrence of coefficient x-2.) Subtracting and dividing by sqrt(y) gives
 z*(y*t_m+1)=B_m(x)+e_m(y), e_m(y)=2lambda^(-m-1/2)/sqrt(y)>0.
The polynomial Q_m(y)=[B_m(4+y)-(2m+1)]/y has INTEGER coefficients, since its numerator vanishes at 0.

Write t=t_m(4+y). For m>=2 define the positive real number delta_m=t-1/4-sqrt(t(t-1/2)). Rationalizing gives
 delta_m=1/[16*(t-1/4+sqrt(t(t-1/2)))], 0<delta_m<1/(28t),
where t>=y+3>=4 and sqrt(t(t-1/2))>t-1/2. For a positive integer R with y=d R^2 we obtain the EXACT identity

 sqrt(N_m(4+d R^2)/(4d))
  = R*Q_m(d R^2)-R/4 + [2m-1/2-F_m(d R^2)]/(d R),      (2)

where
 F_m(y)=z+1/(z+1)-3/2+y*z*delta_m-e_m(y).
Indeed sqrt(N_m/(4d))=R*z*sqrt(t(t-1/2))=R*z*(t-1/4-delta_m); substitute the difference formula for z*y*t and use y*(z-1)/4=1/(z+1). This equality is a polynomial-part identity at infinity, not an asymptotic series assumed without error estimates.

### Uniform estimates for the remainder

For all y>=1 and m>=2, 0<F_m(y)<3. For m>=3 we have 0<F_m(y)<3/y.
Proof: z<3, lambda>y+1, and
 3/(4y)<(z-1)*(1-1/[2(z+1)])=z+1/(z+1)-3/2<2/y.
Also y*e_m(y)<2sqrt(y)/(y+1)^(m+1/2)<=2/(y+1)^m<=1/2. Hence F_m>0. With t_m>=y+3 the positive correction y*z*delta_m<3/28. For m>=3 the stronger t_m>=t_3=(y+3)(y+2)>y^2 gives y*z*delta_m<3/(28y). These bounds prove both assertions. In particular all coefficients 2m-1/2-F_m(y) are positive.

## 4. Lattice constraints in the collision

Apply (2) with R=r,m=i and R=s,m=j. Since both expressions equal sqrt(N/(4d)), their polynomial parts differ by a multiple of 1/4. More precisely, multiplying their equality by 4*d*s gives that
 I=4F_j(d s^2)+(s/r)*(8i-2-4F_i(d r^2))              (3)
is a positive INTEGER (it is 8j-2 minus the integer obtained from the difference of the polynomial parts). This is the new cancellation. The integer property relies on the common d, and is not claimed for distinct squarefree parts.

If q>=28, then 4F_j(d s^2)<12/(q-4)<=1/2, since j>=3. From I>=1 and F_i>0 we get
 r/s<16i-4.                                          (4)
In addition, the two positive remainder numerators in (2) satisfy 2j-1/2-F_j>2i-1/2>2i-1/2-F_i because F_j<1/8 and j>i. As r>s, the remainder on the q-row strictly exceeds that on the p-row. Their difference is a positive multiple of 1/4, and is <2j/(d s). Hence
 d*s<8j.                                             (5)
Consequently p<(16i-4)^2*q and d(q-4)<64j^2, with no bound on prime support. For p>=128 the prior independent index cap i<=11 now bounds j: let C_i=(16i-4)^2. Necessarily 2q(q-3)^(2j-2)<4(C_i q)^(2i-1). For j>i the ratio of the left side to the right side increases in q>=28, as follows from differentiating its logarithm or from the factor q^(2j-2i)*(1-3/q)^(2j-2). Therefore the bound at q=28 suffices. Exact integer comparisons give the following caps J_i on j:
 i=2,3,4,5,6,7,8,9,10,11;
 J_i=5,9,13,17,21,26,30,35,40,45, respectively.
Then d s<8J_i, and r<(16i-4)s. This is a complete finite domain, including unbounded parameters before the proof. It is much smaller than the previous partial approach.

For 5<=q<28, let theta(q)=q*sqrt(q/(q-4))-(q+2)=4*(z+1/(z+1)-3/2), with z=sqrt(q/(q-4)). For each of these 23 q, the distance from theta(q) to every integer exceeds 1/16. This is checked exactly by setting f=floor(sqrt(q^3/(q-4))) and verifying
 (16f+1)^2*(q-4)<256q^3<(16(f+1)-1)^2*(q-4).
For j>=12, y=q-4<=23, z<3, t_j>=2^11, and e_j<2/2^12. Thus
 |4F_j(y)-theta(q)| < 4*69/(28*2^11)+8/2^12 <1/32.
If r/s>=32*(8i-2), then 0<(s/r)*(8i-2-4F_i)<1/32. Equation (3) would give an integer at distance <1/16 from theta(q), contradiction. Therefore for q<28 and j>=12,
 r/s<32*(8i-2).                                     (6)
This bounds p for each q and i<=11, and monotonic growth bounds j. For j<12 the finite q,j give a fixed N_j(q) and a parameter bound by 2p^3<N. These cases need no bound on r/s.

## 5. Actual exact finite verification of the complete branch

verify.py was executed in the local container on 2026-12-17. The three domains exhaust every possibility established above. The code uses only arbitrary-precision integer arithmetic and exact Fraction for the small rational constant; no numerical radicals are used in testing equalities. For p<128 split p-4=d*r^2 by largest square divisor, enumerate all s<r, then compare all increasing sequences below the strict norm cap (1). For p>=128, i<=11. For q>=28 enumerate squarefree d and s with d*s<8J_i, and r in the exact integer interval given by p>=128 and (4). Compute N_j(q) up to the maximum N_i(p) in that interval, require j>i and (5), then binary search r using strict monotonicity in p. For q<28,j<12 use the cubic bound 2p^3<N_j(q) to cap r and binary search; for q<28,j>=12 use (6) and monotonicity to cap all possible j. No arbitrary bound on N,p,q,d,r,s,i,j is imposed. The actual log is:

 p<128 {'parameter_pairs': 128, 'first_rows': 1068, 'second_comparisons': 1669}
 q>=28 J caps {2: 5, 3: 9, 4: 13, 5: 17, 6: 21, 7: 26, 8: 30, 9: 35, 10: 40, 11: 45}
 p>=128 q>=28 {'q_index_rows': 7596, 'index_candidates': 33834, 'nonempty_intervals': 33834, 'binary_evaluations': 330783}
 p>=128 q<28 {'small_j_candidates': 1004, 'nonempty_intervals': 7899, 'binary_evaluations': 86382, 'large_j_candidates': 6895}
 ALL PASS; shifted square-class branch has no collisions.
 elapsed seconds 0.615

This proves the theorem in section 1, subject to formal verification if a Lean submission is sought. The number of binary evaluations is 417165 in the two p>=128 domains; counts are not distinct n. All finite checks are on necessary supersets, and no collision is found even in those supersets.

## 6. General consequence, and exact limitation

The calculation (2) also yields the unrestricted identity for every single nonparabolic crystal row x>=5, m>=2:
 2sqrt((x-4)N_m(x))=4B_m(x)-x-2-4F_m(x-4).
This is a controlled polynomial-part approximation irrespective of any relation between two parameters. In particular for m>=3,x>=17, 0<4F_m(x-4)<1, so the radical lies strictly between consecutive integers, and (x-4)N_m(x) is nonsquare. The stronger statement (x-4)N_m(x) nonsquare for all rows is not inferred from this estimate in the omitted small cases. This single-row property does not on its own exclude arbitrary collisions.

Together with the prior paper theorems pq nonsquare, q(p-4) nonsquare, p(q-4) nonsquare and p(p-4)q(q-4) nonsquare, the present result excludes the last dependence relation among the three square classes [pq], [p(p-4)], [q(q-4)] for q>=5. Thus any remaining nonparabolic collision requires these three classes to be linearly independent in Q*/Q*^2, i.e. their compositum has degree eight. This combined assertion uses the prior paper exclusions; only the shifted-dependent branch and pq nonsquare are proved in this packet. No need to rely on their earlier prime-support assumptions.

For independent classes the two expressions in (2) no longer use the same d, so (3) is not an integer and the decisive lattice step fails. The q=4 case is not covered either. No proof of the full conjecture, Lean run, official submission, or exhaustive literature-deduplication claim. Known simultaneous Pell and S-unit gcd methods (e.g. Bennett, On the number of solutions of simultaneous Pell equations, https://personal.math.ubc.ca/~bennett/paper10.pdf ; Corvaja's survey of S-unit gcd bounds, https://math-tsumura.fpark.tmu.ac.jp/corvaja.pdf) concern fixed data or impose hypotheses requiring verification; they do not immediately exclude the varying independent square classes. No direct arithmetic-tensor-geometry comparison is claimed. The remaining task is a uniform obstruction when the three classes are independent, and the general parabolic branch.
