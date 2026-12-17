# Exact cross-transport determinant, improved uniform bounds, and complete bounded-transfer exclusions

Date: 2026-12-17 JST. Status: unconditional paper lemmas and actual exact finite calculations for the specified regions only. NOT a proof of the full uniqueness conjecture, not Lean verified, no official submission, no priority or exhaustive novelty claim. Original source: Abrate, Barbero, Cerruti, Murru, The Biharmonic Mean, https://arxiv.org/abs/1601.03081. Formal problem registry and Left to Solve parent were checked open in available web snapshots: https://thsis.org/problems/arxiv-1601-03081-unique-crystal-components and https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique . Prior inputs: ../2026-12-17-four-prime-complete/PROOF.md (580b7162def261bf943dad553d6be2042a5411ff) and ../2026-12-17-reduced-quotient/PROOF.md. The earlier square-lift and transport-matrix packets contain related determinant identities; we give the exact relation with the raw cross gcds and derive stronger bounds. The four-prime exclusion remains a prior paper claim, not a fresh independent audit or formal certification.

## 1. Definitions and unrestricted determinant

Let t_0(x)=0,t_1(x)=1,t_(m+1)(x)=(x-2)t_m(x)-t_(m-1)(x)+1, K_m(x)=2t_m(x)-1, N_m(x)=x*K_m(x)*(K_m(x)+1), P_m=N_m-1. The established Vieta classification and monotonicity reduce any distinct crystal collision (the isolated crystal 35 is unique) to p>q>=4,j>i>=2,
 N=n+1=p*k*(k+1)=q*l*(l+1), k=K_i(p)<l=K_j(q).
Put D=gcd(k,l), u=k/D,v=l/D, g=gcd(p,v), h=gcd(q,u), a=u/h,b=v/g, H=gcd(k+1,l+1)/2, d=gcd(p,q). The quantities k,l,D,u,v,g,h,a,b are odd, gcd(u,v)=1, and gcd(D*gh,2H)=1. Write e=gcd(p/g,q/h), p=g*e*P, q=h*e*Q with gcd(P,Q)=1. The balance reduces to
 P*a*(k+1)=Q*b*(l+1).
Since a|u|k, b|v|l, gcd(a,b)=1 and gcd(a,Q)=gcd(b,P)=1, we obtain a|l+1, b|k+1, and gcd(P*a,Q*b)=1. Consequently
 k+1=2H*b*Q, l+1=2H*a*P.
Combining with k=D*h*a,l=D*g*b gives the two exact linear equations
 2H*b*Q-D*h*a=1, 2H*a*P-D*g*b=1.

Define J=4H^2*P*Q-D^2*g*h. Elimination yields
 J*a=2H*Q+D*g, J*b=2H*P+D*h,
 J*a*b=k+l+1,
 J*(v-u)=2H*(g*P-h*Q).
In particular J is a positive odd integer, gcd(J,2H)=1 by its definition, gcd(J,D)=1 by the product identity, and J|(p-q)/e. Writing M=a*b, every collision satisfies
 k+l+1=JM <= M*(p-q)/e < p*M.             (1)

## 2. Exact raw cross-gcd normalization

Put r_a=gcd(k,l+1), r_b=gcd(l,k+1), R=r_a*r_b. The two r factors are coprime, and both divide k+l+1. Since gcd(k+l+1,D)=1, prime-by-prime comparison gives
 R=gcd(k+l+1,k*l).
Similarly gcd(k(k+1),l(l+1))=D*2H*R, because a prime belongs to at most one of k,k+1 and at most one of l,l+1. Hence the reduced parameter ratio gives
 p/d=(v/r_b)*((l+1)/(2H*r_a)),
 q/d=(u/r_a)*((k+1)/(2H*r_b)).
All displayed divisions are exact: r_b|v, r_a|u, and r_a,r_b are coprime to 2H. Since (l+1)/(2H*r_a) is coprime to v, and the analogous quotient is coprime to u, taking gcds shows
 g=(v/r_b)*gcd(d,r_b), h=(u/r_a)*gcd(d,r_a).
Therefore
 a=r_a/gcd(d,r_a), b=r_b/gcd(d,r_b),
 M=R/gcd(d,R), e=d/gcd(d,R).               (2)
For the last equality, put d_a=gcd(d,r_a),d_b=gcd(d,r_b), so d_a*d_b=gcd(d,R). After extracting d/(d_a*d_b) from both p/g and q/h, the remaining factors are d_a*(l+1)/(2H*r_a) and d_b*(k+1)/(2H*r_b). They divide the respective coprime numbers (l+1)/(2H),(k+1)/(2H), so their gcd is one.

Thus J=((k+l+1)/R)*gcd(d,R), and in particular the exact factorization of the reduced parameter gap is
 (p-q)/d=((v-u)/(2H))*((k+l+1)/R).
The first factor is integral because 2H|l-k=D(v-u) and gcd(2H,D)=1. These formulas apply to all possible prime supports, including q=4 and i=2.

## 3. Improved product bound valid for all indices

The recurrence yields k>=K_2(p)=2p-3>p. From (1) M>1; M is odd, so M>=3. If i=2, then 2p^3<N<4p^3 for p>=5. Also l<pM implies l+1<=pM by integrality, so N=q*l*(l+1)<q*p^2*M^2, giving p<q*M^2/2. If q>=6, j>=3 implies l>=K_3(q)=2(q-1)(q-2)-1>=q^2 and N>=q^5. Thus q^2<M^6/2. For q=4,5 this inequality is automatic because M>=3. In every case
 q<M^3/sqrt(2), p<M^5/(2sqrt(2)),
 N< M^15/(4sqrt(2)) < M^15/5.
If i>=3, k>=K_3(p)>p(p-2) and (1) give p<M+2<2M, k+1<=pM. Hence N<p^3*M^2<8M^5<M^15/5.

Theorem A. EVERY collision satisfies N<M^15/5 with M=a*b=R/gcd(d,R). This strengthens the initial coarse constant 32 in the conversational derivation. In particular R cannot divide d. For bounded M this is an explicit effective finite search for all parameters and indices, including the cubic i=2 branch. It does not bound M itself.

## 4. Sharper sparse bound in the minimum transfer

Set A=min(a,b). Re-derive the prior general inequality: C=q*v^2-p*u^2 satisfies C(l+1)=p*u*(v-u)>0 and gh|C since g|p,v and h|q,u and gcd(g,h)=1. Therefore k*gh<p*u^2<q*v^2, yielding k<p*q*A^2. If i>=3, K_3(p)=2p^2-6p+3>p(p-1)>=pq, so a,b>1 and A>=3.

If i>=4 then k>=K_4(p)=2(p-1)^2(p-3)+1>p^3/2 (use p-1>=4p/5,p-3>=2p/5), and k<p^2*A^2, giving p<2A^2 and N<p^5*A^4<32A^14.

For i=3, N<4p^5. Because j>=4, t_j(q)>=(q-3)^3 and N=2q*t_j(q)*(2t_j(q)-1)>=2q*t_j(q)^2>2(q-3)^7. Hence q<3+2^(1/7)*p^(5/7). If p>=64, then p^(5/7)>18 and 2^(1/7)<9/8, so q<(4/3)*p^(5/7). Also k=2p^2-6p+3>(19/10)*p^2. Substitution into k<p*q*A^2 yields p^(2/7)<(40/57)*A^2. Since 9*40^7<57^7 (checked exact integers), p<A^7/3. For p<64 this cap still holds because A>=3. Thus N<4*A^35/243<A^35/60. The i>=4 bounds likewise give p<A^7/3 and N<A^35/60 since A>=3.

Theorem B. Every collision with i>=3 satisfies
 p<A^7/3, N<A^35/60.
This improves the previous p<25*A^7,N<25^5*A^39. The stronger branch bounds are p<2A^2,N<32A^14 when i>=4.

Optional one-sided finiteness for i=2: if a<=B then u=h*a<=q*B. The earlier proved N<75*u^15 yields N<75*B^15*q^15. If j>=9 and q>=6, t_j(q)>=(q/2)^8 implies N>=q^17/2^15, so q^2<75*2^15*B^15. The same bound includes q=4,5 for B>=1. This gives effective bounds for i=2,j>=9 with bounded a. For 3<=j<=8 the prior fixed-index finiteness result (../2026-12-17-bilu-tichy-gcd/PROOF.md) gives finiteness, but not an effective full cap from this argument. Thus bounded a implies finiteness for arbitrary i,j, subject to that prior paper result. This does not handle bounded b alone with i=2.

## 5. Actual finite exclusions, with complete necessary-condition supersets

All scans use integer arithmetic; floating sqrt/cbrt is only an initial estimate and exact corrections enforce floor. The C++ implementations use signed/unsigned 128-bit integers, restrict input ranges and avoid oversized N_(i+1) evaluations by comparison with the current N using exact divisions. In the actual A<=11 run p<=6495723, so N_3<4p^5<2^127. Other recurrence intermediates, discriminants and products in these checked input ranges also fit 128 bits. The code is not offered as an arbitrary unbounded-size implementation.

A-bound scan (i>=3): scan.cpp. For i=3 use 5<=p<=max(63,floor((B^7-1)/3)); for i>=4 use p<2B^2 and k<p^2B^2, increasing i until failure. A necessary filter is an odd divisor z in [3,B] of k or k+1, since a|k,b|k+1 and a,b>=3. For each first row, q>k/(pB^2), q>=4,q<p, N_(i+1)(q)<=N. Determine exact upper q by monotone comparison and test every integer in the interval; require q|N, then discriminant 1+4N/q square and an odd l>k with l(l+1)=N/q, then check A and second recurrence. Every actual collision with A<=B is included; no arbitrary n, p, or index cutoff.

Executed B=11 in contiguous p intervals (each interval process includes i>=4 only if it starts at 5):
5..500000: 499996 i=3 rows, 71 i>=4 rows, 1366864662 q candidates, 12462406 divisible, zero balanced.
500001..1000000: 500000 rows, 1632528079 q candidates, 6481052 divisible, zero balanced.
1000001..1500000: 500000 rows, 976200375 q candidates, 2733821 divisible, zero balanced.
1500001..2000000: 500000 rows, 113407017 q candidates, 266262 divisible, zero balanced.
2000001..6495723: 4495723 rows, zero q candidates.
Total i=3 rows 6495719; i>=4 rows 71; q candidates 4089000133; divisible 21943541; balanced and hits zero. Also executed B=7,9 as smaller diagnostics. Thus every i>=3 collision has A>=13.

M-bound scan (all indices): for i=2, Theorem A proof gives 2q^2<M_cap^6 and 2N<q^3*M_cap^6 for M<=M_cap. scan_product.cpp enumerates all q>=4 in this bound and j>=3 until the latter inequality fails, computing each N=N_j(q). A cubic collision must have p=floor(cuberoot(floor(N/4)))+1 because 4(p-1)^3<N_2(p)<4p^3. Test the exact equality. For i>=3 use p<M_cap+2 and k<p*M_cap and all q in [4,p-1] with N_(i+1)(q)<=N, then exact divisibility, square and recurrence checks; scan_product_sparse.py. Actual M_cap=201: cubic 5742129 q values, 2877774 second rows, zero balanced; sparse 111 first rows, 1448 q candidates, 850 divisible, zero balanced. Also earlier executed cubic 120,168. This is a complete exclusion through 201 with no artificial crystal size or index restriction. Thus EVERY collision satisfies M=a*b>=203 (odd integer). Combined with (2), gcd(k+l+1,k*l)/gcd(d,gcd(k+l+1,k*l))>=203.

check_identities.py actually ran 72072 synthetic exact balanced quotient diagnostics verifying the determinant, raw cross-gcd identities and exact rational-constant comparisons. These are not claimed to be actual crystal collisions and do not substitute for the algebraic proofs. Actual logs are included in run.log.

## 6. Scope and remaining gap

These results restrict arbitrary-prime-support collisions, not just the previously bounded-prime cases. They do not establish an absolute upper bound on M or A, and the unbounded-transfer region remains unresolved. The i=2 branch with bounded b alone is also not resolved by the one-sided argument. No Lean run, official submission, full proof, or comprehensive prior-art audit.
