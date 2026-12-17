# Cross-discriminant square-class exclusion for arbitrary crystal indices

Date: 2026-12-17 JST. Status: unconditional paper proofs of two infinite subfamilies, with exact finite dependencies executed; not a proof of the full conjecture, not Lean verified, no official submission or exhaustive novelty/priority claim. Original: Abrate et al., The Biharmonic Mean, https://arxiv.org/abs/1601.03081 . Public problem registry https://thsis.org/problems/arxiv-1601-03081-unique-crystal-components and Left to Solve parent https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique were consulted; both retrieved snapshots identify the conjecture as open. Input: previous recurrence classification, ../2026-12-17-smaller-complement-uniform/PROOF.md (551d096b4497eed75f4d86ac86aabca2120e8b84), and ../2026-12-17-transfer-determinant/PROOF.md (6a46273902a73cd4743bc34d934ab5d21e1b06b3). Earlier same-real-quadratic-unit rigidity is a different exclusion, in ../2026-12-17-common-unit-rigidity/PROOF.md. The present proofs require neither the earlier four-prime support exclusion nor the bounded-transfer scans.

## 1. Statement and exact equations

Let t_0(x)=0,t_1(x)=1,t_(m+1)(x)=(x-2)t_m(x)-t_(m-1)(x)+1, K_m(x)=2t_m(x)-1, N_m(x)=x K_m(x)(K_m(x)+1), P_m=N_m-1. The Vieta classification and strict monotonicity give any collision (other than the isolated, unique 35) as p>q>=4, j>i>=2, k=K_i(p)<l=K_j(q), N=n+1=N_i(p)=N_j(q). The sums of the respective pairs are p(k+1),q(l+1); let their absolute component differences be A,B. Define X=2k+1, Y=2l+1, Delta=p-q. Then
 p X^2-q Y^2=Delta,
 4A^2=p(p-4)X^2+2p^2 X+p^2+4p+16,
 4B^2=q(q-4)Y^2+2q^2 Y+q^2+4q+16.
These follow by direct substitution from N=p k(k+1)=q l(l+1) and A^2=p^2(k+1)^2-4(N-1), with the analogous identity for B.

Theorem 1: every collision has q(p-4) nonsquare.
Theorem 2: every collision with q>=5 has p(q-4) nonsquare.
All indices and prime supports are allowed.

Useful recurrence bounds: k>=2p-3, X>=4p-5; for i>=3, k>=2(p-1)(p-2)-1>p(p-2). For j>=3, l>=2(q-1)(q-2)-1>=q^2 when q>=6. The difference recurrence gives (x-3)^(m-1)<=t_m(x)<=x^(m-1) for x>=4,m>=1 (the upper follows from (x-2)t_m-t_(m-1)+1<=x t_m). Thus N_m(x)>=2x*t_m(x)^2 and N_m(x)<4*x^(2m-1). For i=2, N_2(p)=p(2p-3)(2p-2) satisfies 2p^3<N_2(p)<4p^3 for p>=5 and, more precisely, 4(p-1)^3<N_2(p)<4p^3.

## 2. Proof of Theorem 1

Assume r^2=q(p-4), r>0 integral. Put s=sqrt(p(p-4)), W=rY, Z=2A, T=(p-4)Delta. Then W^2=s^2 X^2-T, Z^2=s^2 X^2+2p^2 X+p^2+4p+16. In particular 0<T<s^2, so
 s*(X-1/X)<W<sX.
The positive integer Z-W would have to satisfy p+2<Z-W<p+3 if p>=12, as follows.

Lower bound:
 Z^2-(W+p+2)^2 > 2*(p^2-(p+2)s)*X+12+T>0,
since p^4-(p+2)^2*s^2=12p^2+16p>0.

Upper bound:
 Z^2-(W+p+3)^2
 < 2*(p^2-(p+3)s)*X+T+7-2p+2*(p+3)s/X.
For p>=12, s>p-9/4 by squaring, so (p+3)s-p^2>3(p-9)/4. Also T<=(p-4)^2 and 2(p+3)s/X<p since X>=4p-5. Thus the last display is strictly below
 -3(p-9)X/2+p^2 <= -3(p-9)(4p-5)/2+p^2 < 0.
For the last inequality use p-9>=p/4 and p>=12. Hence Z-W lies strictly between consecutive integers, contradiction.

For 5<=p<=11, exact enumeration of q with 4<=q<p and q(p-4) square gives only (5,4),(8,4),(9,5),(10,6),(11,7). In each case set m=floor(p^2/s) and choose X0 as below. Put C=p^2+4p+16+T, s0=floor(1000s)/1000, s1=s0+1/1000. These rational bounds satisfy s0<s<s1. Exact rational arithmetic verifies both
 2(p^2-m*s1)X0+C-m^2>0,
 2(p^2-(m+1)*s0)X0+C-(m+1)^2+2(m+1)*s0/X0<0,
and positive/negative signs of the respective linear coefficients. The first expression is increasing in X, the second decreasing. Therefore for all X>=X0 they prove m<Z-W<m+1. The certificates (p,q,m,X0,lower,upper) are:
 (5,4,11,131,21983/500,-1839156/3275),
 (8,4,11,27,51371/500,-247568/1125),
 (9,5,12,31,4938/125,-306142/775),
 (10,6,12,35,13234/25,-27297/875),
 (11,7,13,39,11603/20,-120811/975).
For p=5, X0=131 corresponds to i=4; the two indices i=2,3 have N=280,2760, respectively. Neither admits an integral l for q=4 since 1+N is not a square. All other X0 are 4p-5 and cover every i>=2. This completes Theorem 1.

## 3. Proof of Theorem 2: general inequalities

Assume q>=5 and r^2=p(q-4). Now put s=sqrt(q(q-4)), W=rX, Z=2B, T=(q-4)Delta. Then
 W^2=s^2 Y^2+T, Z^2=s^2 Y^2+2q^2 Y+q^2+4q+16.
In particular 0<W-sY=T/(W+sY)<T/(2sY). For any positive integer m,
 Z^2-(W+m)^2
 =2(q^2-ms)Y+q^2+4q+16-m^2-T-2m(W-sY).       (*)
The positive integer Z-W must be compatible with these bounds.

For q>=10:
 q^2-(q+2)s>6, because q^4-(q+2)^2*s^2=12q^2+16q and the sum q^2+(q+2)s<2q^2;
 q^2-(q+3)s<0, since (q+3)^2*s^2-q^4=q*(2q^2-15q-36)>0.
Consequently (*) with m=q+3 is negative for all i,j, since the constant q^2+4q+16-m^2=7-2q is negative.

If i>=3, then Y>2p(p-2), T<p^2, and (q+2)/(sY)<1 since s>q-3 and Y>=19. With m=q+2, (*) is therefore greater than 12Y+12-2p^2>0. This yields q+2<Z-W<q+3, impossible.

For 5<=q<=9, put m=floor(q^2/s). The five values m are 11,10,10,11,12, respectively. Exact integer comparisons (see verify.py) give
 q^2-ms>1/3; q^2-(m+1)s<0;
 q^2+4q+16-m^2>=-60; q^2+4q+16-(m+1)^2<0; m/s<6.
Thus (*) at m+1 is negative, and at m it is greater than 2Y/3-60-6p whenever Y>30 (because T<5p and 1+m/(sY)<6/5). For i>=3, Y>=4(p-1)(p-2)+1, and p>=8 (the pairs with p=6,7, q>=5 fail the assumed square condition by direct check). The lower expression is positive already for p=8, and increases thereafter. Hence m<Z-W<m+1, contradiction. This excludes all i>=3 and all q>=5.

## 4. Cubic branch i=2

For q=5,...,9 and p>=400, Y^2=1+4N/q>8p^3/q, so Y>2p^(3/2)/sqrt(q)>=(2/3)p^(3/2). In particular Y>30 and 2Y/3-60-6p>0. The preceding interval proof applies. The remaining square-condition pairs have q=5,...,9, q<p<400. The exact scan below finds no balanced quotient candidates with odd l>k.

For q>=10, q^2-(q+1)s>q+2 since s<q-2. As Y>p, T<qp and (q+1)/(sY)<1, (*) at m=q+1 is positive. Its value at m=q+3 is negative by section 3. Thus the only possible integer is Z-W=q+2. Substituting m=q+2 in (*) gives the exact necessary equality
 T*(1+2(q+2)/(W+sY))=2*(q^2-(q+2)s)*Y+12.
Since q>=10, (q+2)/s<2, Y>=19 and q^2-(q+2)s>6, it follows that
 T>(12Y+12)/(1+2/Y)>10Y.
On the other hand T<qp and Y>2p^(3/2)/sqrt(q), so p<q^3/400.

This forces j<=4: if j>=5 then N>=2q(q-3)^8>=q^9/128, whereas N=N_2(p)<4p^3<q^9/16000000, contradiction. Thus j=3 or 4, with q>=10.

To get a finite absolute q cap in this branch, suppose q>=1000. Since N>=q^5 and N<4p^3, one has p>50q (q^2>=10^6>4*50^3). Thus T=(q-4)(p-q)>(9/10)qp. Also q^2-(q+2)s<7: square (q^2-7) against (q+2)s, the difference (q+2)^2*s^2-(q^2-7)^2=2q^2-16q-49>0 for q>=11. The equality then gives T<14Y+12<15Y. Using N<4p^3,
 Y=sqrt(1+4N/q)<(9/2)*p^(3/2)/sqrt(q).
Combining the estimates gives p>q^3/5625. Since j<=4, N<4q^7, and N>2p^3 yields p<2^(1/3)q^(7/3)<(4/3)q^(7/3). Hence
 q^(2/3)<7500, q^2<7500^3<650000^2.
For 10<=q<1000 the last cap is automatic. Thus every possible collision in this entire branch is in the explicit finite set 10<=q<650000, j=3,4.

## 5. Executed exact finite verification

The companion verify.py was executed locally with Python 3, using integer isqrt, exact integer Newton cube root, and Fraction arithmetic. All small-parameter interval certificates in sections 2 and 3 pass. Section 2 exceptional indices 2,3 pass. The small-q cubic scan enumerated 64 square-condition pairs q<p<400, q=5,...,9, with zero balanced candidates. The large-q cubic scan enumerated ALL 1,299,980 pairs (q,j) with 10<=q<650000,j=3,4. Each N=N_j(q) has at most one possible p in the cubic row, p=floor(cuberoot(floor(N/4)))+1, by the strict cubic sandwich in section 1. The program computes it exactly and checks p>q and N_2(p)=N, then the square condition. There were zero balanced candidates in this entire finite set even before the square-condition filter. Actual execution: ALL PASS, 3.115 seconds. This is a complete check of the proven finite region, not evidence of general collision absence. Theorem 2 follows.

## 6. Consequences and outstanding problem

For q>=5 the previous results exclude pq square (same parameter square-class recovery) and p(p-4)q(q-4) square (same real-quadratic unit rigidity). Together with Theorems 1 and 2, the three real quadratic fields Q(sqrt(pq)), Q(sqrt(p(p-4))), Q(sqrt(q(q-4))) must be pairwise distinct in a collision. This does not assert their square classes are linearly independent: their product class is (p-4)(q-4), not yet excluded. For q=4, Theorem 1 implies p-4 is not square. All other distinct-field collision cases remain open. These exclusions use the component discriminants directly rather than an upper bound on prime support or transfer product, but do not prove an absolute upper bound on the latter or solve the conjecture. No Lean run, official submission or exhaustive prior-art deduplication.
