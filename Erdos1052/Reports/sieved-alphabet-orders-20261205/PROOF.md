# Sieved forest alphabets and exponent-order moments (2026-12-05)

M/C/P/O; original H2 remains open. Exact target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Start ledger ac374da9bb724df50f2e69aa7b3bf47df6bb2b91, saved target b4cacd7f1dd8fc29de375938c713eb77fdb3a623. The following uses the exact necessary balance E=(2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p, with distinct ordinary primes outside {2,5}. No parity, X, depth or leaf-count cap.

A is the global set of ordinary primes whose recursively factored complete descendant tree T has distinct labels and F(T)=prod(1+1/v)<2. Every actual ordinary prime belongs to A. At a row v+1=2^h5^w prod(children), h>=1,w>=0; H(p),W(p) sum h,w over T. Cancellation p F(T)=2^H5^W. Distinct actual source roots have disjoint trees. X is total W on binary forest plus v5(binary source); Y is total H on five forest.

## Improved global moments (M/C)
sum_A p^(-29/50) <= 2^4128970;
sum_A 100^(-W(p)) p^(-29/100) <= 2^15458326.

For (s,lambda,rho)=(29/50,1,499/500) or (29/100,1/100,99/100), take Q=85085=5*7*11*13*17. Valid states avoid zero mod5 and 0,-1 mod7,11,13,17 (29700 states). Mark 3, its unique supplier and that supplier's parent if present; outside these all vertices and children are 1 mod3, hence h+w odd. Mark each q in {7,11,13,17} and its unique supplier, at most eight more. Mark leaves and branch vertices. With L leaves, n<=2L+10 marks. Unmarked unary runs use z->2^h5^w z-1 mod Q with h+w odd. Weight x^h y^w where x>=2^-s,y>=lambda*5^-s are rational upper bounds.

Let Aop sum all such transition weights. Stored positive vectors verify Aop u<=rho u. Extend u by zero outside the states; f(z)=u(z-1). Write h=1+2j,w=2k or h=2+2j,w=1+2k. For j,k in 0..63, the truncated sum is x sum x^(2j)y^(2k) f(2*4^j*25^k*z) plus x^2*y times the corresponding sum at 20*z. Omitted tail <=max(u)*(x^129+x*y^128)/((1-x)(1-y)). Upward fixed-point integer multiplication and geometric doubling give upper row bounds; independent CRT/Horner verification confirms both vectors. Rational bases checked by integer powering. Floating proposals do not certify anything.

Sum all finite regular-run weights <=K=(max u/min u)/(1-rho). Allow unrestricted first regular row from a mark with weight sum f0=x/[(1-x)(1-y)]; G=1+f0*K bounds each of n slots above marks (skeleton edges and above root). Ordered skeleton shapes <=4^n; all labels determined bottom up by h,w, so overcount safe.

NEW reserve delta only at leaves: split off 2^[-delta(h+w)] and sum residual using bases 2^[-(s-delta)],lambda*5^[-(s-delta)] (5>2), with rational upper sum f_leaf. Leaves have distinct pairs (h,w), at most t^2 with h+w<=t, so sum(h+w)>=(2/3)L^(3/2). By cancellation and F(T)^s<2, total moment <=2 sum_{L>=1}(2L+10)D0^(2L+10)2^[-(2delta/3)L^(3/2)], D0=4 max(1,f0,f_leaf)G. Choose d with 2^d>=D0 and L0=ceil((6(d+1)/delta)^2). Terms with L>=L0 <=2^[(d+1)(10-2L)], smaller terms <=2^[(d+1)(2L0+10)]; bound 2^[(d+1)(2L0+10)+bitlength(L0)+3]. Certificate 1: delta261/500,d24,L0=82574. Certificate 2: delta203/800,d23,L0=322043. This improves prior 0.61 and 1/3 moments; constants still huge. The sum over all labels is finite, not the set of labels.

## Dual dyadic-charge moment (M)
For every integer m>=1 take s=1/m, lambda_H=1/(8(m+1)). With x=lambda_H*2^-s,y=5^-s, (1+1/m)^m<=sum 1/j!<=3<5 gives y<=m/(m+1). Thus x<=1/16 and 8x<=1-y; f=x/[(1-x)(1-y)]<=2/15. Overcount all ordered rooted shapes (<=4^(N-1)) and all h,w assignments, using cancellation. Then
sum_A p^(-1/m) [8(m+1)]^(-H(p)) <=2 sum_{N>=1}4^(N-1)f^N=2f/(1-4f)<=4/7.
This requires no bound on any charges; it is a weighted moment and not an unweighted count for unbounded H.

## Exponent-layer moments (M, conditional count)
For source beta in {2,5}, n=b*u,b=2^k,u odd, each odd prime power r^j|u gives quotient Qr=(x^r+1)/(x+1), x=beta^(b*r^(j-1)), dividing beta^n+1. LTE: r|Qr implies r|x+1 and v_r(Qr)=1. Qr>r except (x,r)=(2,3), excluded in H2. Thus p!=r divides Qr, p not dividing x+1, ord_p(beta)=2b*r^j. Such p is ordinary (ord_5(2)=4). Distinct layers have distinct witnesses. Actual witness trees disjoint.

Fix theta>0. A layer r^j is available if some p in A of order 2^(k+1)r^j, some k>=0, satisfies p<=(r^j)^theta. For moment (s,lambda), take c(r,j)=minimum corresponding charge W or H among available witnesses, zero for unweighted. Distinct layers have distinct representatives; tau=s*theta gives sum_{available}lambda^c(r,j)*(r^j)^(-tau)<=C. Relaxed family D consists of n with all its odd layers available, permitting different k among witnesses. Put c(n)=sum of their costs. Euler product:
sum_D lambda^c(n)n^(-tau) <= (1-2^-tau)^(-1) exp(C),
since prod_{i<=j}lambda^c(r,i)<=lambda^c(r,j).
Actual n with small witnesses for every layer at actual k has c(n)<=X on binary W-side or <=Y on five H-side. Count through B at corresponding transfer <=K is <=lambda^-K exp(C) B^tau/(1-2^-tau). For binary unweighted theta=3/2 gives tau=.87; W-weighted theta=3 gives tau=.87. Five-side arbitrary theta, choose integer m>theta, tau=theta/m<1. No proof of universal small witnesses, no exclusion of an infinite sparse family or unbounded transfer, no absolute exponent cap.

## Negative diagnostic with both exact source integers (M)
For fixed 1/2<s<1, choose a=2r,e=t with arbitrarily large distinct primes r=1 mod8,t=1 mod6, beyond the finite excluded indices (satisfying original numerical H2 congruences). For r>5 every ordinary factor of 2^(2r)+1 has order4r; for t>3 every ordinary factor of 5^t+1 except 3 has order2t. Sorted nonbase distinct factors p_i>=2qi+1 (q=r or t), and there are O(q) of them by source magnitude. Sum p_i^-s=O(q^(1-2s)). Choose r_j,t_j successively beyond 2^j and all previous nonbase prime factors. All nonbase factor sets then disjoint, with convergent total s-moment, arbitrarily small outside the fixed prime3 by choosing larger indices. Existence of primes 1 mod a fixed modulus is classical Dirichlet, or follows by taking a prime divisor of Phi_L(N) for N divisible by L and all primes up to an arbitrary threshold. This constructs a fixed sparse pool containing both genuine sources' ordinary factors for unbounded numerical pairs, with no within-pair ordinary source collision. NOT a claim of squarefree factors, descendant closure, A membership, bounded charges, or E. Extends earlier Fermat-only obstruction, not an H2 counterexample.

## Status
Targeted previous weighted-forest, primitive/order budget, leaf-budget, fixed-transfer and prefix records read; no exhaustive reproof of all archive or historical priority claim. Exact row verification in Python/NumPy twice, independent method twice; quotient and order regressions twice. Local full certificate and scripts in ZIP; condensed proof here. Both bounded-X and unbounded-X original H2 remain open. No progress percentage increase; no old-repository or official assignment changes.
