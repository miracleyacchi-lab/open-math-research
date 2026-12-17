# Shifted square-class dependence: integer Kronecker determinant and absolute index reduction

2026-12-17 JST. Status: unconditional partial paper theorem and exact finite exclusion; NOT a proof of the original conjecture, not Lean checked or submitted. No priority or exhaustive literature audit. Target: Abrate et al., The Biharmonic Mean, https://arxiv.org/abs/1601.03081 ; https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique and https://thsis.org/problems/arxiv-1601-03081-unique-crystal-components list the original problem as open in retrieved snapshots. The parent website snapshot is not fresh enough to certify individual current branch verdicts.

## Cross-research audit

Consulted the existing Friedland shared ledger, the projected bilinear-span proof in Friedland/Workstreams/RECT-H3/2026-12-15/whole-third-negative-layer/PROJECTED_COMPONENT.md, CrossResearch/2026-12-16/TensorRank-UnitaryPerfect-ProofNotes.md, CrossResearch/LeftToSolve/LEDGER.md and KAHN6-ALL-FIELDS-20261217.md. Reused the exact nonzero-minor and tensor-product viewpoints, not any unproved Friedland endpoint. The December 11, 2026 preprints Arithmetic tensor geometry and Adelic comparison for tensors and Hodge filtrations were consulted through https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026 and https://github.com/openai/math/tree/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026 (including the accessible main.tex comparison-theorem statements). Their comparison results have specific approximation, height and certificate hypotheses; no direct application to this conjecture is established. Instead the following elementary Kronecker determinant implements an archimedean smallness versus integral nonvanishing argument. Related simultaneous Pell/Lucas-intersection methods include Max Alekseyev, On the intersections of Fibonacci, Pell, and Lucas numbers, arXiv:1002.1679; their fixed-sequence setting alone does not yield a uniform exclusion in both varying parameters.

Prior input: recurrence classification, ../2026-12-17-cross-discriminant-exclusion/PROOF.md and ../2026-12-17-transfer-determinant/PROOF.md. The new theorem is independent of the prior four-odd-prime exclusion and bounded-transfer scans, and does not assume the correctness of the earlier cross-discriminant interval exclusions.

## 1. Statement and exact equations

Let t_0(x)=0,t_1(x)=1,t_(m+1)(x)=(x-2)t_m(x)-t_(m-1)(x)+1, K_m(x)=2t_m(x)-1, N_m(x)=x*K_m(x)*(K_m(x)+1), P_m=N_m-1. By the established Vieta classification and monotonicity, a collision of distinct components has p>q>=4, j>i>=2,
 N=n+1=N_i(p)=N_j(q), k=K_i(p), l=K_j(q).
The isolated 35 is unique. In this packet assume q>=5 and (p-4)(q-4) is a square, equivalently
 p-4=d*r^2, q-4=d*s^2,
where d is a positive squarefree integer and r>s>=1 are integers.

Theorem. Under these assumptions any collision satisfies
 N < 11664*p^12*q^9/d^8,
 i <= 10.
The first bound is purely elementary; the second uses a complete exact finite check with the proved parameter cap. No restriction on prime support.

Let A,B be the absolute component differences in the two factorizations. The sum identities give
 A^2=(p-4)*N+p^2*(k+1)+4,
 B^2=(q-4)*N+q^2*(l+1)+4.
Indeed the first is p^2*(k+1)^2-4*(N-1); the second is analogous. The recurrence gives t_m(x)>=(x-3)^(m-1) and t_m(x)<=x^(m-1) for x>=4, m>=1, so
 2x*(x-3)^(2m-2)<=N_m(x)<4x^(2m-1) for m>=2.
Also N=N_i(p)>=N_2(p)=p*(2p-3)*(2p-2)>2p^3 for p>=5.

We will use pq nonsquare, and can prove it directly: if p=d0*r0^2,q=d0*s0^2, then, with X=2k+1,Y=2l+1,
 (r0*X-s0*Y)*(r0*X+s0*Y)=r0^2-s0^2>0.
The first factor is a positive integer. The second exceeds r0^2 because X>=4p-5>r0. Contradiction.

## 2. Cancellation and integral Kronecker determinant

Put V=sqrt(N). For x=p or q, write m_x=k or l, respectively, and E_x for the corresponding component difference A or B. Since x*m_x*(m_x+1)=N,
 x^2*(m_x+1)=x^(3/2)*V+x^2/2+delta_x,
 0<delta_x<x^(5/2)/(8V).
This is obtained by rationalizing sqrt(1+4N/x)-2V/sqrt(x). Define c_x=x^(3/2)/(2sqrt(x-4)). Then
 E_x^2-(sqrt(x-4)*V+c_x)^2
   =x^2/2+4+delta_x-x^3/(4(x-4)).
For x>=5, N>2p^3>=2x^3, so delta_x<x/(8sqrt(2)). Also x-4>=x/5. The absolute value of the last display is <x^2 (lower bound >-3x^2/4, upper bound <x^2/2+4+x/(8sqrt(2))<x^2). Dividing by the sum of the two positive square roots, which is >2sqrt(x-4)*V because E_x>sqrt(x-4)*V, gives
 |E_x-sqrt(x-4)*V-c_x|<x^2/(2sqrt(x-4)*V).       (1)

The leading terms of s*A-r*B cancel exactly. Define the INTEGER
 W=2*d*r*s*(s*A-r*B),
 and positive radicals alpha=s^2*p*sqrt(d*p), beta=r^2*q*sqrt(d*q).
By (1),
 |epsilon|:=|W-alpha+beta| < (alpha*sqrt(p)+beta*sqrt(q))/V.   (2)
Here alpha^2=d*s^4*p^3, beta^2=d*r^4*q^3 are integers. In the Friedland-style tensor-product form consider
 U=[[0,alpha^2],[1,0]], T=[[0,beta^2],[1,0]],
 L=W*I_4-U tensor I_2+I_2 tensor T.
This is an integer 4x4 matrix; its four eigenvalues over R are W+-alpha+-beta. Its determinant is
 F=(W^2-alpha^2-beta^2)^2-4*alpha^2*beta^2.
It is nonzero: if any eigenvalue were zero, W^2-alpha^2-beta^2 would be +-2*alpha*beta. The left is rational, the right irrational because alpha*beta=d*s^2*r^2*p*q*sqrt(pq) and pq is nonsquare. Furthermore d^2 divides F, since d|W and d divides both squared radicals. Thus |F|>=d^2.

On the other hand beta/alpha <=5sqrt(q/p), alpha/beta <=5sqrt(p/q), because x-4>=x/5 for x>=5. Equation (2) and V>sqrt(2)*p^(3/2) yield
 |epsilon|/alpha <6/(sqrt(2)*p)<1,
 |epsilon|/beta <6/sqrt(2*p*q)<1.
The three other factors in the determinant have absolute values <3alpha, <3beta, <3(alpha+beta): they are epsilon+2alpha, epsilon-2beta, epsilon+2(alpha-beta). Hence
 d^2<=|F|<27*alpha*beta*(alpha+beta)*|epsilon|.
Using alpha < p^(3/2)*q/sqrt(d), beta < p*q^(3/2)/sqrt(d),
 alpha+beta<2*p^(3/2)*q/sqrt(d), |epsilon|<2*p^2*q/(sqrt(d)*V),
 obtain
 d^2<108*p^6*q^(9/2)/(d^2*V).
Squaring proves N<11664*p^12*q^9/d^8. This is an exact determinant obstruction, not an appeal to generic rank or an unverified adelic theorem.

## 3. Absolute index reduction

For p>=128, suppose i>=12. Then the recurrence lower bound and Bernoulli's inequality give
 N>=2p(p-3)^22 >=2p^21*p^2*(1-66/p)
   >=2*128*(128-66)*p^21 >11664*p^21,
contrary to the norm bound (q<p,d>=1). Thus i<=11 for p>=128.

Suppose i=11 and p>=128. Then
 N>=2p(p-3)^20>=2p^21*(1-60/p)>11664*p^21/3^9.
The norm bound consequently gives q>p/3. For p>=400 this implies q>132, and j>=12 gives
 N>=2q(q-3)^22>=2q^23*(1-66/q)>q^23>(p/3)^23.
Since N=N_11(p)<4p^21, this yields p^2<4*3^23, so p<=613655. The same cap includes 128<=p<400.
If p>=2000 and j>=13, then q>p/3>144, and similarly
 N>=2q(q-3)^24>q^25>(p/3)^25,
so p^4<4*3^25<2000^4, impossible. Thus i=11,p>=2000 forces j=12.

It remains to exclude i>=11 for p<128 (using the norm cap to bound i), i=11 for 128<=p<2000, and i=11,j=12 for 2000<=p<=613655. These are exact finite domains, not arbitrary search cutoffs.

## 4. Executed complete finite verification

The standard-library Python script verify.py was actually executed in the local container, no floating arithmetic used. For each p in the derived ranges, it recovers d,r by finding the largest r whose square divides p-4; since (p-4)/r^2 is squarefree, every q in the specified square class is exactly 4+d*s^2 with 1<=s<r. For p<128 it enumerates i from 11 until N_i(p)>=11664*p^21 (strict monotonicity). For 128<=p<2000 it checks i=11 and q>p/3; in both ranges the q-row recurrence is tested to first crossing of N_i(p). For the final range it checks i=11,j=12 with the proven q>p/3 restriction. A polynomial congruence filter mod 11,13,17,19,23 rejects only impossible exact equalities; every surviving pair is evaluated by arbitrary-precision integer recurrence.

Actual output:
 small p {'first_rows': 209, 'pairs': 193}
 mid p {'first_rows': 1872, 'pairs': 1397}
 large p {'pcap': 613655, 'nontrivial_shift_rows': 239810, 'pairs': 894163, 'exact_comparisons': 110}
 PASS 0.699 seconds
No collision. The exact finite check closes all i>=11 in the shifted-dependent square-class branch. It is not Lean verification.

## 5. General gap remains

With previous cross-square-class exclusions, q>=5 collisions with i>=11 would require three independent square classes [pq], [p(p-4)], [q(q-4)]: the product of all three is [(p-4)(q-4)]. Pairwise independence alone did not rule out the product relation, which is the branch controlled here. This combined statement depends on those earlier paper results, not fresh full verification. For the shifted-dependent branch i<=10 remains open; j and parameters may be unbounded. For three independent square classes the leading-term cancellation with an integer W is unavailable: replacing r,s by radicals produces conjugates with terms of size sqrt(N), so the determinant estimate above does not extend. An unconditional comparison/height theorem establishing a useful integral rank deficit for that branch has not been proved. The q=4 parabolic branch is also not addressed by the new theorem. No full proof or absolute parameter bound, no official submission, no Lean run.
