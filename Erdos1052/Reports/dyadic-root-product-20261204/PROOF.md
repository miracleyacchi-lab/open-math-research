# Second-order root-product congruence and Mersenne children — 2026-12-04

M/C/P/O. Original H2 unchanged/open. Starting ledger 5bf9c98200dc908503094275eb08f16bf6343449. Exact saved H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 retrieved; source pointer, verification/workflow, recent phase and dense-antichain reports consulted. No exhaustive archival reproof or literature priority claim.

## M1: universal second-order congruence

For any integers u_i=M x_i let Q=prod(1+2u_i), A=prod(1+u_i). Elementary expansion gives A-1-(Q-1)/2=sum_(j>=2)(1-2^(j-1))*e_j(u), divisible by M². Equivalently induction maintains A=1+Ms,Q=1+2Ms+2M²t with updates s'=v+s+Mvs,t'=t+vs+2Mvt. For ANY group of ordinary roots p_i=1 mod 2M, Q=prod p_i, h_i=v2(p_i+1), w_i=v5(p_i+1), J=product of their immediate ordinary children, exact unique supply implies

2^(sum(h_i-1)) 5^(sum w_i) J = (Q+1)/2 mod M².

Applies to either source and any actual cyclotomic root packet with correctly identified Q, arbitrary deeper descendants. In particular h_i=1 removes the power of 2 on the left.

## M2: high-dyadic binary source

Under exact E, a=2^k u, u odd,k>=3. Direct source 5-charge=0. Every binary root p has order of 2 with v2=k+1, hence p=1 mod8, and the supplementary quadratic reciprocity law and Euler criterion give p=1 mod 2^(k+2). Take M=2^(k+1). For B=min(a-1,2k+2), W=sum root w, J immediate child product, M1 gives 5^W J=1 mod 2^B. For k>=4 B=2k+2. Exact forest cancellation 2^H 5^X=(2^a+1)F(D2), H>=1,F(D2)<2 gives 5^X<2^a+1<5^(a/2), so W<=X<a/2. Since source product=2 mod3, some root p=2 mod3 supplies 3 as immediate child.

Write J=C prod_(r in S)(2^r-1) separating all actual Mersenne-prime immediate children; 2 in S, distinct prime exponents, C odd. Let epsilon=+/-1 such that epsilon*C=1 mod4. Reduction mod4 forces (-1)^|S|=epsilon. Hence 5^W (epsilon C) prod_(r in S,r<B)(1-2^r)=1 mod2^B. The group 1 mod4 has generator 5 of order 2^(B-2), by the valuation v2(5^(2^t)-1)=t+2. Let l_B(z) be its unique inverse exponent (5^l z=1). W is a residue l_B(epsilon C)+sum l_B(1-2^r) mod2^(B-2), with mandatory exponent 2. All low subsets give different residues: their least differing r changes product mod2^(r+1). Compatible with projection to smaller B.

## M/C3: complete star class over a certified transfer range

If C=1, ALL immediate children are pure Mersenne leaves, so every ordinary binary tree is a star and W=X. Let m_B=min least nonnegative subset residue with 2 mandatory. Then X>=m_B, also a>2m_B, for every a where the squared-modulus congruence projects to B. For a=2^k,3<=k<=512, exact enumeration gives m_B>=2^(k-1) (B=7 at k3, 2k+2 otherwise). This excludes the entire indicated dyadic interval, without transfer restriction. Fixed B=1026: deterministic Lucas-Lehmer and trial division give exponents 2,3,5,7,13,17,19,31,61,89,107,127,521,607; all 8192 subsets containing 2 checked. m_1026 has bitlength 1009. For every k>=512, regardless of u, C=1 forces X>=2^1008 by projection to this FIXED modulus. Hence no exact E with a=2^k,k>=3,C=1 and X<2^1008, even for k>512. Not a bounded search on a alone. No bound on C or X, no assertion all trees are stars, no proof that increasing this projection terminates for every fixed X.

## M4: genuine pure star with multiplier-two ancestors

Pure center p0=2^h L-1,h>=1,L=prod distinct Mersenne-prime children, nonempty. Let r be least child exponent, q=2^r-1. Ancestors p_i=2p_(i-1)-1, i<=j, satisfy p_i=2^i(p0-1)+1=1-2^(i+1) mod q. If j>=r-1, q divides later label >q, impossible for primes. Hence j<=r-2. For h>=2 v2(p0-1)=1; h1 and odd child count gives 2, h1 and even count gives r+1 (distinct minimum exponent). Thus k+2<=v2(p_j-1)<=j+r+1<=2r-1, so every leaf exponent r>=ceil((k+3)/2). Starting directly at a single Mersenne leaf gives j<=r-1 and r>=k+2. Standalone Mersenne root impossible. Arbitrarily many children allowed, no claim for arbitrary intervening multipliers or the charged tree from the relaxed dense model.

Any disjoint collection G of such pure root components has F(G)<=1/(1-2^(2-R)), R=ceil((k+3)/2), k>=3. Indeed partition into leaf paths, each with parent>=2child-1. Path from M_r has product at most (q+1)2^l/(2^l(q-1)+1)<1/(1-2^(1-r)); leaf exponents globally distinct and sum_(r>=R) 2^(1-r)=2^(2-R). Thus their abundance uniformly tends to 1 with growing k even if leaf count grows. At fixed X>0 other components must carry the nonvanishing binary target. No bound on remaining components.

C: actual local Python and independent Node BigInt scripts twice each, byte-identical within each implementation; all 510 rows and 2,320,724 subset checks agree, 172 LL indices, 14 retained exponents. Python 4000 exact product-identity and 1200 pure-broom controls; finite controls are not H2 solutions. Independent script and summary in this directory; full local proof and Python source in downloadable archive. Standard inputs: https://mathworld.wolfram.com/Lucas-LehmerTest.html and https://www.mersenne.org/various/math.php (deterministic LL); quadratic reciprocity/order. Graham path method is prior art. https://www.erdosproblems.com/1052 remains open. Local Lean/Lake/Elan/leanchecker absent. Three arithmetic candidates only; no formalization of the entire theorem or LL certificates yet.

O: bounded-X general forests with non-Mersenne children and non-broom structures, arbitrary unbounded X, odd e and all other exponent branches remain open. No absolute a cap in unrestricted H2. No official submission/lease/beat/note changes, no old repository writes.
