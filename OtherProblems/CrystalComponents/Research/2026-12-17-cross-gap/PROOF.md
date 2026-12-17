# Crystal components: elementary cross-block gap bounds and bounded sum-gcd exclusion

Date: 2026-12-17 JST. Status: unconditional partial paper proofs and exact bounded-region enumeration, not a solution of the original conjecture. No Lean verification, official submission, or claim of priority. Prior sources: the classification of Abrate et al., The Biharmonic Mean (2016), https://arxiv.org/abs/1601.03081 ; ../2026-12-17/PROOF.md (four-block identities were mentioned without independent certification); ../2026-12-17-common-unit-rigidity/PROOF.md (bb11ceeb83ea46fadbe7f1148d257d6dacb92ab8); ../2026-12-17-transport-matrix/PROOF.md. The Left to Solve parent page https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique was retrieved and explicitly lists R3.H3 open, R3.H1 and R3.H2 proved. The individual R3.H3 page could not be retrieved. No exhaustive literature-deduplication claim.

## 1. Definitions and exact four-block decomposition

Use t_0=0,t_1=1,t_(i+1)(p)=(p-2)t_i-t_(i-1)+1, and P_i(p)=2p*t_i(p)*(2t_i(p)-1)-1. By the established Vieta classification, a distinct pair collision (other than the isolated crystal 35, which has no collision) has p>q>=4, j>i>=2, n=P_i(p)=P_j(q). Both parameter and index monotonicity follow directly from the difference recurrence. Write the corresponding odd positive components as ab=cd=n, sorted internally, with a<c<=d<b. Since S^2/(n+1+S) increases for S>0, the larger sum S=a+b corresponds to p; U=c+d corresponds to q.

Put k=2t_i(p)-1, l=2t_j(q)-1, N=n+1. Thus N=p*k*(k+1)=q*l*(l+1) and S=p(k+1)=N/k, U=q(l+1)=N/l (the unique positive solutions of the quotient equations S^2=p(N+S), U^2=q(N+U)). In particular S|N and U|N, so gcd(a,b)=gcd(c,d)=1: a common prime would divide the corresponding sum and n, contrary to N=n+1. Also k,l are positive odd and l>k.

Let x=gcd(a,c), y=a/x, Y=c/x; gcd(y,Y)=1 and the product equation gives b=XY,d=Xy for some positive integer X. The component coprimalities show that x,X,y,Y are pairwise coprime, and all four are odd. Since c>a, Y>y, and since d>=c, X>x. Hence
a=xy, b=XY, c=xY, d=Xy.
The coordinate pairs (x,X) and (y,Y) can be interchanged, with c,d exchanged if necessary. In either case x<X, y<Y, and U=xY+Xy.

## 2. Elementary sum-gcd theorem

Set D=gcd(k,l), u=k/D, v=l/D, G=gcd(S,U). Then u,v are odd coprime positive integers, v>=u+2, and S=Gv,U=Gu from kS=lU. G is even. The balance becomes
Gv=p(Du+1), Gu=q(Dv+1).
Consequently
J:=G^2-pqD^2=pq*(D(u+v)+1)/(uv)>0.
It is a positive integer. Since D(u+v)+1<2Dv, we have u<2pqD and k<2pqD^2<2G^2.
Also G^2>pqD^2>=4pD^2, whence p<G^2/(4D^2).

Stronger exact identities follow by elimination:
Ju=q(pD+G), Jv=p(qD+G),
J(k+1)=G(G+qD), J(l+1)=G(G+pD).
Since qD<G, k+1<2G^2/J, and therefore
N=p*k*(k+1)<G^6/(D^2*J^2)<=G^6.    (A)
In particular every actual collision has G>(n+1)^(1/6). No upper bound on G is inferred.

As XS-xU=(X^2-x^2)Y and XU-xS=(X^2-x^2)y, with gcd(y,Y)=1, we have G|(X^2-x^2). Interchanging the coordinate pairs also gives G|(Y^2-y^2). Moreover S|N and S=a+b give G|a^2-1, because modulo G we have b=-a and ab=-1. Define L=gcd(X^2-x^2,Y^2-y^2,(xy)^2-1). Then G|L and N<L^6 (indeed N<G^6<=L^6). This certifies the four-block divisibilities mentioned in the first packet and connects them to an unconditional size bound. It applies even if a block equals 1 and if q=4.

## 3. Bounded cross-gap theorem, with no Baker bound

Choose either coordinate pair, calling it (x,X). Let w=X-x, a positive even integer. Since S/U=(xy+XY)/(xY+Xy)<X/x (multiply both sides and cancel), the quotient formulas give
p/q=(S/U)^2*(N+U)/(N+S)<(X/x)^2=(1+w/x)^2.    (B)
Also G<=X^2-x^2=w(2x+w)=M. In combination with G^2>pqD^2 this gives p*x*D<G*X<=M*X.

For q>=5, define lambda_z=(z-2+sqrt(z(z-4)))/2. The common-unit packet gives the strict inequality lambda_p^(2i-1)>lambda_q^(2j-1) for a collision, which does not require the two quadratic fields to agree. For completeness: let z=1/lambda, T_i=(sum_{r=0}^{i-1}z^r)(sum_{r=0}^{i}z^r), s_i=(1+z)z^(i-1)/2; the exact normalized expression is (P_i+1)/4=lambda^(2i-1)*R_i(z), R_i=T_i(T_i-s_i). For i>=2, both polynomial factors have nonnegative coefficients, positive nonconstant coefficients, and R_i(z) strictly increases in z. Also T_(i+1)>T_i and s_(i+1)<s_i for 0<z<1, so R increases in i. Since z_p<z_q and i<j, R_i(z_p)<R_j(z_q); equality of P forces the stated unit inequality.

Now (log lambda_z)'=1/sqrt(z(z-4)) <=sqrt(q/(q-4))/z for z>=q. By (B) and log(1+w/x)<w/x,
2(j-i)*log(lambda_q)<(2i-1)*log(lambda_p/lambda_q)
<2(2i-1)*sqrt(5)*w/x.
Using log(lambda_q)>=log(lambda_5)>2/sqrt(5) gives x<5iw. The logarithm inequality follows from log z>2(z-1)/(z+1) for z>1 (derivative), evaluated at lambda_5=(3+sqrt(5))/2. If q=4, (B) gives 5/4< (1+w/x)^2; x>=9w would imply 5/4<=(10/9)^2, a contradiction. Thus x<9w<=5iw also for q=4.

Since G<=M<(10i+1)w^2, the sum-gcd theorem implies
k<2(10i+1)^2*w^4.
But t_i(p)>=(p-3)^(i-1) by the recurrence, and k>=t_i(p). Hence
2^(i-1)<2(10i+1)^2*w^4,   (C)
(p-3)^(i-1)<2(10i+1)^2*w^4.
The first inequality gives an explicit finite index cap: 2^(i-1)/(10i+1)^2 strictly increases for i>=3 and tends to infinity. Find the first i>=3 where (C) fails, then all greater i fail too. Alternatively, for i>=34 one has (10i+1)^2<2^(i/2), true at 34 and preserved by the ratio bound; thus i<4+8log_2 w in that range, and universally i<34+8log_2 w.

Finally
p<M*X/x=2wx+3w^2+w^3/x
<max{w(w+1)(w+2),(10i+4)w^2},
where one bounds the convex function on [1,5iw] by its endpoint values (strictness of the preceding inequality handles the first endpoint). This proves effective finiteness for every fixed bound on either cross-gap, uniformly in p,q,i,j and n. It does not bound w absolutely. More explicitly N<4G^5 X/x<=4(10i+1)^5*w^10*(1+w)<=[6(10i+1)^5*w^11], with strict final inequality inherited from N's bound. Hence N<6(341+80log_2 w)^5*w^11. In particular for any fixed positive rational epsilon, w<=N^(1/11-epsilon) implies effective boundedness of N, since a positive power of N grows faster than the fifth power of its logarithm.

## 4. Complete cross-gap enumeration (integer-only)

The included verify.py loops over each positive even w<=W and i up to the first failure of (C); it enumerates p from 5 below the explicit convexity cap and stops at failure of the additional power bound or k bound. These stopping conditions are monotone in p. Components are computed by U_0=0,U_1=1,U_(r+1)=(p-2)U_r-U_(r-1)+2, a=2U_i-1,b=2U_(i+1)-1. For every odd x<5iw with gcd(x,w)=1, put X=x+w. Necessarily x|a,X|b, k<2M^2,p*x<M*X; retain all such cases. Recover y=a/x,Y=b/X, test y<Y and pairwise coprimality, sort the other pair (xY,Xy), and test the crystal quotient exactly. For a true collision every step is necessary, including the test of a smaller second sum (p>q). Conversely a hit would be a genuine collision. No arbitrary parameter or index cutoff is introduced.

Actual local run: python verify.py --max-gap 60
RESULT {'max_gap': 60, 'gaps': 30, 'index_cases': 1077, 'first_rows': 3074807, 'divisible_pairs': 23033, 'ordered_cross_pairs': 20330, 'hits': 0}
Thus every collision satisfies both X-x>=62 and Y-y>=62. These are complete bounded-gap exclusions, not a search merely over small n.

## 5. Complete bounded-G enumeration (integer-only)

The included verify_sum_gcd.py scans every p>=5 with p<C^2/4 and every i>=2 such that k=2t_i(p)-1<2C^2. By the sum-gcd theorem these encompass every collision with G<=C. For each such row, S=p(k+1), N=kS. Enumerate even divisors G of S up to C via the prime factorizations of p and k+1; skip G unless G^2>4p and k<2G^2. Let v=S/G. Enumerate every positive odd divisor D of k with 4pD^2<G^2. Put u=k/D; require 1<=u<v and gcd(u,v)=1. The second sum is U=Gu, and the second parameter must be q=Gu/(Dv+1), so test exact divisibility and 4<=q<p. If U^2-4(n) is a nonnegative square with the correct parity and recovered factors >1, the pair is a genuine distinct crystal decomposition: U^2=q(N+U) and n=N-1. No second-index cutoff is needed. The bounded prime-factor table is sufficient since both p,k+1<=2C^2.

Actual local run: python verify_sum_gcd.py --max-gcd 2000
RESULT {'max_sum_gcd': 2000, 'first_rows': 1002239, 'sum_divisors': 2672818, 'quotient_candidates': 2095896, 'balanced_pairs': 19, 'hits': 0}
Thus every collision must have G>=2002 (G even) and L>=2002. This simultaneously covers both cubic/sparse and sparse/parabolic possibilities. The arithmetic results are computationally verified by Python, not Lean/kernel-certified.

## 6. Remaining gap

An arbitrary potential counterexample must have large gaps in both coordinate directions and a large common divisor of their squared differences and (xy)^2-1. The elementary inequalities (A)--(C) do not imply that this configuration is impossible, nor give an absolute bound on either cross-gap or G. The full R3.H3 and original conjecture remain open. No official submission, Lean verification, or exhaustive novelty audit. All claimed exact scan counts above come from executed programs in this turn.
