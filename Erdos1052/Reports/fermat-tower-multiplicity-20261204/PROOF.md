# Fermat-tower multiplicity constraints (2026-12-04)

Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, partial mathematical result. Assume actual exact balance (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod(p), distinct ordinary primes outside 2,5, a>0 even, e>=41, 8 not dividing e. Let a=b*u, b=2^k, k>=1, u odd; X=v5(2^a+1)+sum binary descendants v5(p+1). Ordinary valuations imply unique suppliers and disjoint complete descendant forests. For d|u take Q_d=Phi_(2d)(2^b); Q_d F(S_d)=2^H_d 5^W_d, F(S)=prod(p+1)/p, sum W_d=X, F(P)<2.

## Packet ingredient (rederived, not new)
W_1>=1: b=2 gives 5; b=4 impossible (17 supplies 9). For b>=8, D5 contains 3, or 13->7, or 313->157->79 according to e odd, e=2 mod4, e=4 mod8, respectively. Their abundance products are 4/3,16/13,320/313. Thus F(D2)<313/160, whereas pure Q_1 needs F>=2^(b+1)/(2^b+1)>=512/257. When b>=4 the base Q_1=2 mod3, coprime to 5, supplies 3 through some ordinary root. Odd e supplies 3 in D5 instead.

For d>1 write m=b*d/rad(d), t=2^(-m)<=1/4, D=b*phi(d), eps=mu(rad(d)). The Mobius product f=Q_d/2^D=(1+t)^eps E has 1-S<=E<=1/(1-S), S<=t^3/(1-t)<=4t^3/3<=1/48 (all other divisor exponents odd >=3). Since (1+t)(1-S)>1, sign(f-1)=eps. Positive pure packets require F>=47/30 because f<=60/47 and fF is a dyadic power >1; at most one, and none if b>=4 or e odd by disjoint supply of 3. Negative pure packets have 47/60<=f<1 and fF=1. Hence F<1/(1-t) using S<t^2, forcing every leaf exponent h of its prime 2^h-1 to exceed m. If m+1 absent, distinct odd prime exponents h>=m+3. Partition into disjoint ascending paths starting at leaves l, with p_i>=2^i(l-1)+1. Telescoping yields path abundance <=(l+1)/(l-1), hence total F<=1/(1-t/3). But F>= (1+t)(1-S)>1/(1-t/3): A=(1+t)(1-t/3)>=1+7t/12, A<=5/4, A(1-S)>=1+23t/48. Contradiction. Thus pure negative packets force actual prime 2^(m+1)-1, and in particular prime m+1.

## New uniform multiplicity cap
Let F_i=2^(2^i)+1, r_0=3, choose a prime r_i|F_i congruent 2 mod3 (exists since F_i=2 mod3). Distinct Fermat numbers are coprime; ord_{r_i}(2)=2^(i+1). B_s=max(4,r_1-1,...,r_s-1). For q^j||u the prime-power packets q^(t+1), 0<=t<j, have negative sign and m=b*q^t. If m+1 composite, cost W>=1. At most X-1 such packets by base. A progression with positive first t<=L and period L gives at least floor((j-1)/L) charged packets, hence j<=LX.

For k odd and q!=3 use positive even t, divisor 3; for q=3 and any k choose positive t<=4 solving b*3^t=-1 mod5, period 4. If v2(k)=i>=1, b=-1 mod r_i; for q!=r_i use positive multiples of r_i-1; for q=r_i use odd t mod2 and divisor 3. Each divisor proper by size. Thus v2(k)<=s implies j<=B_s X.

If 2^(s+1)|k then b=1 mod each r_i, i<=s. For q distinct from r_i with even order d modulo r_i, t=d/2 mod d gives proper divisor r_i, hence j<=dX<=B_sX. For q=r_i (i>=1), mod3 yields a positive progression of period 2 for either parity of k; q=3 handled above. Therefore for all even a:
j>B_sX => 2^(s+1)|k, q!=r_i and ord_{r_i}(q) odd for every 0<=i<=s.
The relative fraction of reduced residue classes modulo product r_i is 2^(-sum v2(r_i-1))<=2^(-(s+1)(s+2)/2), not a solution density.

Explicit r=(3,5,17,257,65537,641) gives B_5=65536. Then j>65536X forces 64|k, q=1 mod4294967295, q^5=1 mod641. The five fifth roots are 1,357,472,531,562. For q=1+t*4294967295, the least positive even t in each class is 1282,1104,726,376,40 respectively. Hence q>=171798691801; relative reduced residue fraction 2^-38. In particular every odd prime q below that threshold has j<=65536X, without any restriction on k. No assertion that the threshold itself is prime or gives a solution.

## New odd-factor grid
If odd prime ell|k, write u=prod q_i^j_i, g_i=ceil(j_i/ell). Negative prime-power packets with t multiple ell have m+1 a nontrivial odd-power factorization, so sum g_i<=X-1. More generally all nonempty even support divisors are positive and charged (k>=3), E(j)=sum_{S nonempty even}prod_{i in S}j_i. Odd supports with each positive exponent 1 mod ell give perfect ell-th-power m, hence charged, O(g)=sum_{S odd}prod g_i. Thus 1+E(j)+O(g)<=X, in particular prod(1+g_i)<=X. If u has >=2 primes, sum j_i<=E(j)+1, by pair products; hence Omega(u)<=X+1 (<=X if b>=4 or e odd), a consolidation of positive-packet bounds.

## Scope
Bounded X with unbounded Omega(u) requires, on a subsequence, u=q^j, j->infinity, v2(k)->infinity, all odd prime divisors of k tending to infinity if present, and progressively narrower odd-order residue constraints on q. Bounded multiplicities with unbounded k or q and the tower residual remain. Unbounded X gives relative constraints only. Original H2 is not proved, no absolute a upper bound. Prior odd-a branch not reproved. No assumed forest depth or size cap, no new literature priority claim.

Starting ledger blob c637b9b97a0e3498a4fdfa02b15c93e3408fdd61; compare 2026-12-02 prime-power-budget and 2026-12-04 coupled-transfer-determinants, which already include pure-packet ingredients. Prior detailed README on new main returned 404; the necessary ingredients are rederived. Exact H2 Lean type not independently retrieved in this turn. No official submission, old-repository write or assignment change. Arithmetic regression only; full forest theorem not formalized.
