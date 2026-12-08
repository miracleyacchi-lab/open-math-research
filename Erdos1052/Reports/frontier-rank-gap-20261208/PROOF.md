# Reduced-frontier rank gap for both literal sources
2026-12-08. Paper proof M, exact regression C, arithmetic helpers P (uncompiled at publication), original H2 O.

Let a,e>=1 and P be distinct ordinary primes outside 2,5 satisfying E=(2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod(p). All literal H2 filters and both e parities retained. Exact target archived blob b9ea54b770ec502f2dc5884bfa3e4178546b9985. Prior CRT cover and fixed-transfer child-frontier-leaf-cap (blob 3b8be6acbb76b746f67edc18134421116565870e) compared. The latter already gives a sharper fixed-transfer binary cutoff. No archive-wide reproof or priority claim.

## Reduced frontier
For B>=3 let A=P intersect [3,B]. Each ordinary prime has exactly one supplier, counting both source integers and all p+1 rows with multiplicity. Ordinary children q|p+1 satisfy q<p. Thus A is downward closed in the ordinary forest. R is the product of its roots, H=sum_A v2(p+1), W=sum_A v5(p+1), N=2^H5^W; F(A)=prod_A(1+1/p)=N/R in reduced form. Empty product 1. v2(E) gives H(P)=a because v2(5^e+1)=1; v5(E) gives W(P)<=e. So H<=a, W<=e, 1<=F(A)<2.
For B=2^t,t>=2, each root has a distinct leaf. Leaf p=2^h5^w-1, h>=1,w>=0,h+2w<=t, and except p=3, h+w odd since otherwise 3|p. For each w at most ceil((t-2w)/2) eligible h. Hence with m=ceil(t/2), L(t)=1+m(m+1)/2, number of roots<=L(t), R<=2^(t L(t)).
Choose one child per nonleaf to partition P into disjoint leaf-starting paths. Upward p_next>=2p-1, odd labels, so at most one label per shell (2^j,2^(j+1)] on any path. Number of starting leaves <=floor((j+2)^2/4) by counting all h>=1,w>=0,h+2w<=j+1, without parity. Therefore sum_(p>2^u)1/p <= sum_(j>=u)(j+2)^2/2^(j+2)=(u^2+6u+11)/2^(u+1).

## Two-source gap
b=min(2^a,5^e), M=max(2^a,5^e), T_b=2b/(b+1). F(P)=T_b/(1+1/M), delta=T_b-N/R>0. Let m0=min(2^H,5^W). If b<4R, b+1<=4R and D=2bR-(b+1)N is a positive integer divisible by the own prefix charge 2^H or 5^W according to b. Thus delta>=m0/(4R^2). If b>=4R, 2-F(A)>=1/R while 2-T_b<1/(2R), so delta>1/(2R), implying the same weak bound since m0<=N<2R. More precisely if b=beta^c, prefix own charge S and cross charge V, other base gamma, delta>=beta^S/((b+1)R)=F(A)/((b+1)gamma^V)>=1/((b+1)gamma^V).
If no label lies in (B,2^u] and M>=2^u, use 1-prod(1-z)<=sum z, z=1/(p+1), and F(P)<2. Then delta<2/M+2 sum_(p>2^u)1/p <= (u^2+6u+13)2^-u.

## Effective cutoff
U(z)=z+2 ceil(log2(z+16))+6 for nonnegative integer z. Put l=ceil(log2(z+16)). Since z+16<=2^(ceil(z/2)+4) by induction in steps of two, 2l<=z+9. At u0=U(z), u0+3<=2z+18<=2(z+16), so 4(u0^2+6u0+13)<=20(z+16)^2<2^(u0-z); the polynomial times 2^-u is strictly decreasing for u>=0. Hence for u>=U(z), (u^2+6u+13)2^-u<2^-z/4.
Take z=ceil(log2(R^2/m0)), u=max(ceil(log2 B)+1,U(z)). z>=0 by N<2R and empty case. M>=2^u forces a label in (B,2^u]. For B greatest label in A, R>=B and m0<=sqrt(N)<=R, hence z>=ceil(log2 R); next label <512(R^2/m0)(z+16)^2. For b>=4R replace z with K=ceil(log2 R), next label <512R(K+16)^2 whenever M>=2^U(K). For fixed e and growing a use z=H+ceil(log2(5^e+1)), since R<=2^H5^e and own charge gap. Thus next label <512*2^H*(5^e+1)*(z+16)^2 under M>=2^U(z) and b=5^e.
Uniform f(t)=U(2tL(t)) forces a label in (2^t,2^f(t)] if M>=2^f(t). If min(2^a,5^e)>=2^f1(t), f1(t)=U(tL(t)) suffices. Asymptotics f~t^3/4,f1~t^3/8. f(t)+4<=2(2tL(t))+19<=t(t+1)(t+3)/2+4t+19<=(t+4)^3. This improves prior numeric-label cutoff 64(B^2+1) in logarithmic scale, not a uniform bound on a.

## Cover cap and actual divergent families
Suppose P partitioned into J0 pieces, each starting at its least label, each with <=L0(B) labels if start<=B, L0 nondecreasing. t0=2, t_(i+1)=f iterated J0 L0(2^t_i)+1 times at t_i, i=0..J0. If M>=2^t_(J0+1), every band has more labels than old-start pieces can supply, so each needs a new start. J0+1 disjoint bands contradict J0 pieces. Therefore log2 M<t_(J0+1), max(a,e)<t_(J0+1). For CRT cover J,d use J0=J(d+1), L0(B)=d B(B+1). No uniform J,d or cover cost proved.
Diagonal extraction of any actual divergent sequence stabilizes finite intervals. If a,e both diverge, every stable nonempty prefix with greatest label B and frontier R must have next label <512R(ceil(log2 R)+16)^2; if e fixed use fixed-e charge bound above. Inherited source estimates give bounded X -> bounded e and unbounded X -> a,e both diverge. Neither branch excluded in general. Frontier R can diverge; no absolute a,e,X cap or completion percentage increase.

## Verification
Independent stdlib script and primary local audit each twice byte-identical; summary.json contains actual counts and local hashes. Synthetic controls not H2 witnesses. Two elementary Lean helper candidates, root import atomic, local Lake unavailable exit127; pending CI not acceptance. Main proof not formalized. No official checker/submission/lease/role/old-repository operation.
