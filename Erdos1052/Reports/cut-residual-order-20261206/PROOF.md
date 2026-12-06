# Cut residuals, source-gcd bounds, and protected-order counting (2026-12-06 JST)

M: mathematical proof; C: exact finite regressions; O: original H2 remains open. Start ledger 5e8b3fb2c0dcc283d95528505bcd697250fb0740. Exact saved H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 independently retrieved unchanged. Reviewed residual-triples fa637fb131672ba7a3408e13c3e7a1cb6735f6d2, cyclotomic-core-ceilings, common-ancestor-rigidity, low-leaf-order-hull 49a21298152e46df46599c2c61aff25384e79395, joint-uncoloured-core, distributed-path, divisibility-transfer and relevant ledger records; source pointer, workflow, verification read. Targeted continuity, not archive-wide reproof or literature-priority claim. Erdős #1052 and Formal Conjectures remain open. Background: Subbarao–Warren (1966), DOI 10.4153/CMB-1966-018-4; Graham (1989), Fibonacci Quarterly 27, 317–322 (p318 chain construction checked visually); Maciejewski arXiv:2605.20475 abstract gives bounded-box elimination/thinness, not finiteness. New proofs below elementary; the earlier whole-region chain criterion is used only for an explicitly stated optional corollary.

## 1. Exact cut identities

Let E be (2^a+1)(5^e+1)prod_(p in P)(p+1)=2^(a+1)5^e prod_P p, a,e>=1 and P distinct ordinary primes outside {2,5}. Ordinary supply is unique, giving two disjoint complete source forests. Put (beta,gamma,n)=(2,5,a) or (5,2,e), Q=beta^n+1, c=v_gamma(Q), S the selected full source forest. For each vertex define b_p=v_beta(p+1), w_p=v_gamma(p+1). For subsets use H(A)=sum b_p, W(A)=sum w_p, F(A)=prod(1+1/p). In exact E, (1+beta^-n)F(S)<2 and H(S)<n: transfer X=c_2+W_2(D2), Y=H_2(D5)=floor(X log2 5) are positive, and the own sums are a-Y and e-X. (The H_2, W_2 here refer to ordinary 2- and 5-adic valuations; throughout the proof H always means the selected base's own valuation.) Equivalently H(D5)=e-X when beta=5. All local statements until the reconstruction of E work for a single actual complete distinct-label source satisfying these two strict inequalities.

For any ancestor-closed A subset S, its complement I is complete downward-closed. Let R_I be the product of roots of I, R_0(A) the product of actual source roots omitted from A. Put v=n-H(A)>=1, M(A)=gamma^(c+W(A)) R_I, u(A)=M(A)-beta^v. Exact cancellation:

  Q F(A)=beta^H(A) M(A),
  u(A)=beta^v [(1+beta^-n)F(A)-1].

Thus 1<=u(A)<beta^v, gcd(u(A),beta)=1. Moreover gcd(Q,M(A))=gamma^c R_0(A) exactly: ordinary roots of I comprise untouched source roots and boundary children, all ordinary labels distinct, and only the former divide Q. This includes the empty cut (u=1) and the full cut. For distinct ordinary-prime subsets A,B, F(A)!=F(B): cancel common labels, then the largest prime of their symmetric difference occurs in a denominator and in no numerator of the remaining factors. Hence the pair (H(A),u(A)) determines A uniquely by the cut identity.

## 2. Elementary source-gcd theorem

For beta=2 or5, positive integers n,v with 1<=v<=n, and 1<u<beta^v coprime to beta, define G=gcd(beta^n+1,beta^v+u). For any integer B>=1, the B+1 residues jv mod n, 0<=j<=B, placed in B intervals of equal length n/B give 1<=h<=B,k integer with |hv-kn|<=n/B. Put r=hv-kn, r_+=max(r,0), r_-=max(-r,0). The congruences beta^n=-1 and beta^v=-u mod G give

  G | beta^(r_+) - (-1)^(h+k) u^h beta^(r_-).

The displayed integer is nonzero because u>1 and gcd(u,beta)=1, also when r=0. Its absolute value <=2 beta^|r| u^h. Thus log_beta G<=1+n/B+B log_beta u. Take t=log_beta u in (0,n), B=ceil(sqrt(n/t)); then n/B+B t<=2sqrt(nt)+t<3sqrt(nt). Therefore

  **log_beta G < 1+3 sqrt(n log_beta u).**

This is an elementary moving-exponent bound, not a probabilistic or asymptotic gcd assumption. More precise bound 1+inf_(B>=1 integer)(n/B+B log_beta u) is also available. Applied to ANY nonempty cut with u(A)>1,

  **log_beta(gamma^c R_0(A))<1+3 sqrt(n log_beta u(A)).**

If u(A)=1 and A nonempty, beta5 is impossible: c=1 and every ordinary vertex spends positive 2-charge, so v2(M(A))>=2 but v2(5^v+1)=1. For beta2, H(A)>=1, so v<n, and M(A)=2^v+1. The gcd of 2^n+1 and 2^v+1 equals 2^g+1 for g=gcd(n,v) if both reduced exponents odd, and 1 otherwise (Euclidean plus-power gcd identity). In the first case n/g>=3, hence gcd<=2^(n/3)+1. Also reconstruct an exact smaller E by replacing a by v and D2 by I, retaining e,D5. Indeed new direct 5 valuation is c+W(A), so X unchanged; new own total H(I)=H(S)-H(A) gives v-H(I)=Y. No automatic preservation of all original H2 filters; none claimed. If an omitted source root is primitive (ord_p(beta)=2n), any nonempty cut with u=1 is impossible for beta2 as H(A) in (0,n); beta5 already impossible. No use of an unproved cap on transfer or subtree size.

## 3. Root domination and mandatory deficit

For a vertex z, A_z is its inclusive path from the true source root p0(z), so C(z)=Q/p0(z)=gcd(Q,M(A_z)). If u_z=u(A_z)>1, section 2 gives

  **log_beta p0(z)>n-1-3 sqrt(n log_beta u_z).**

If u_z=1 use log_beta C(z)<1+n/3 from the preceding unit-residual analysis. For any integer K>=1 and n>=max(9,81 log_beta K), both cases give every z with u_z<=K a root p0(z)>beta^(2n/3-1). Two distinct such roots would have product >beta^(4n/3-2)>=beta^(n+1)>Q; impossible. Thus all nonempty path-prefix cuts of residual at most K belong to one root component (or there are none). This holds at moving K, no assumption of near-tight existence or transfer cap. When beta5 or u_z>1 the stronger root bound is near-total logarithmic mass at fixed K.

Let T_z be complete subtree, M_z=beta^H(T_z) gamma^W(T_z)=z F(T_z), t_z=H(A_z), L_z=max(0,n-t_z-log_beta M_z). Inherited elementary prime path telescope F(A_z)<=(z+1)/(z-1), since parent>=2 child-1. Thus F(A_z)-1<=2/(z-1)<=3/z<6/M_z, and u_z=beta^-t_z+(1+beta^-n)beta^(n-t_z)(F(A_z)-1)<10 beta^L_z. This also directly reproves the residual-to-deficit implication of residual-triples. For any level L>=0 let Z_L={z:L_z<=L}; K=10 beta^L may be used (integer when L integer). If n>=max(9,81(L+log_beta10)), the whole Z_L lies inside a single root tree. For every u_z>1, section 2 also gives

  **9n (L_z+log_beta10)> [log_beta C(z)-1]_+^2.**

In particular put C_min=Q/max_root(p), for a nonempty S. If log_beta C_min>=epsilon*n with epsilon>0, then L_z>[(epsilon*n-1)_+]^2/(9n)-log_beta10 for every u_z>1. This applies to ALL vertices for beta5, and for beta2 if C_min>2^(n/3)+1 or if there are at least two ordinary primitive roots (every path omits at least one). Thus in a diffuse-root regime the entire fixed-L region is empty for sufficiently large n; this is not a proof that such a regime occurs. This necessary linear non-saturation explains why existence of a near-tight vertex is a genuinely new obstacle, not a permissible assumed premise.

## 4. Protected order: count all cuts, not only adjacent vertices

Let M0>=2 be any integer coprime to beta dividing M(A) for every cut in a family. It need NOT divide Q. If u(A)=u(B), then beta^(n-H(A))=beta^(n-H(B)) mod M0, hence ord_(M0)(beta) divides H(A)-H(B). Equal heights force A=B by section 1. If all heights lie in an interval of length H0 and all residuals lie in 1..K, at most K(1+floor(H0/ord_(M0)(beta))) cuts occur. More precisely replace K by the number of integers u in 1..K with -u in the cyclic subgroup generated by beta mod M0. If ord_(M0)(beta)>H0, every residual is distinct in the entire family, independent of branching.

Five: each nonempty path cut has v2(M(A_z))=1+W(A_z)>=2 and u_z=3 mod4. Set H=H(S)=e-X, s0=ceil(log2(H+1))+2. For s>=2 ord_(2^s)(5)=2^(s-2) by binomial lifting from 5=1+4, including s=2. Thus ord_(2^s0)(5)>H. Among ALL path cuts (not just a single path) with 1+W(A_z)>=s0 and u_z<=K, residuals are distinct and congruent to3 mod4, so at most floor((K+1)/4) such vertices. On any one root-to-leaf path there are at most s0-2 vertices with 1+W(A_z)<s0, because W grows by at least1 at each vertex. Consequently

  **# {z on any five-source path : u_z<=K} <= ceil(log2(H+1))+floor((K+1)/4).**

For integer L>=0 this gives #Z_L along a path <=ceil(log2(e-X+1))+floor((10*5^L+1)/4), improving prior O(sqrt(e)) to O(log(e+1)) at fixed L. Prior common-ancestor-rigidity section2 establishes Z_L is a chain when 2L<=X, so the same bound holds for the entire Z_L in that range. No new assumption on X. This is a vertex count, not a bound on its own-charge total.

Binary: ord_(5^s)(2)=4*5^(s-1) for s>=1, by elementary lifting. If s is chosen so that order>H(S), then all path cuts with c+W(A_z)>=s and u_z<=K have distinct residuals coprime to5, at most K-floor(K/5) vertices over the whole forest. This statement is conditional on crossing the threshold, not on global X being bounded or large. For either base, if p is an ordinary source root with order 2n, all path cuts outside its component omit p and have mutually distinct residuals; none is 1, hence at most K-1 such vertices. If there are two primitive roots, cover the full forest by the two families that omit one of them; total <=2(K-1). Under the root domination condition in section3, the one component containing all low-residual vertices omits at least one primitive root, so <=K-1 globally. For five replace K-1 by floor((K+1)/4). No claim two primitive roots universally exist.

## 5. All toggle families: residual entropy bound

Fix any ancestor-closed A0 and choose r distinct available frontier vertices B (roots of S minus A0). Every A_J=A0 union J, J subset B, is an ancestor-closed cut. Write A*=A0 union B, h_B=sum_(p in B)b_p, N=2^r. Let M0 coprime to beta divide M(A_J) for all J; e.g. gamma^(c+W(A0)), or an untoggled boundary root. Define o=ord_(M0)(beta), or o=1 for M0=1 (the same-height injectivity remains valid). Put m=1+floor(h_B/o). By section4 (or height injectivity alone for modulus1), each residual value occurs at most m times. Sorting the N positive integer residuals gives j-th value >=j/m, so sum>=N(N+1)/(2m). On the other hand, G(A)=(1+beta^-n)F(A)-1 increases with A, and

  u(A_J)=beta^(n-H(A0)-H(J)) G(A_J)
          <= beta^(h_B-H(J)) u(A*).

Sum over all subsets, obtaining

  **2m u(A*) prod_(p in B)(1+beta^b_p) >= 2^r (2^r+1).**

For o>h_B we have m=1. E.g. r binary frontier vertices with b_p=1 force u(A*) >=(4/3)^r/2; r five frontier vertices with b_p=0 force u(A*) >=(2^r+1)/2. This is a necessary cost on actual residuals from freely toggling available vertices, not an assumption of bounded width. No requirement that any individual vertex be near-tight. Moduli can be protected boundary primes and need not be source factors. Large u or large own heights may satisfy these inequalities.

## 6. Validation and scope

audit.py executed twice using Python3.13.5/SymPy1.14.0; outputs byte-identical. All computations are integer or Fraction; Dirichlet bound tested via G^B<=beta^(B+n)u^(B^2), not floating approximation. 27092 Dirichlet gcd certificates (including local cut cases), 14280 unit-residual gcd identities, 136 large-index relaxed arithmetic root-domination controls, 8 admitted complete local sources for n<=36, 75 local cut identities, 200 protected residual classes/3 spacing pairs, 263 toggle inequalities, 81 near-tight residual comparisons, 63 primitive-root protected checks, 14 two-primitive-root checks, 42 five path counts, 21 five global late checks, 8192 capacity controls, 3 known exact E controls outside H2, 1 nonempty exact reconstruction. ZERO nonempty actual local cases at the conservative root-domination threshold (3 threshold checks); the large-index cases are arithmetic controls, not genuine high-index prime forests. Counts overlap; same-code rerun not independent end-to-end implementation. No proof by finite testing. No local Lean/Lake and no new kernel verification. Original H2 and #1052 OPEN, no absolute uniform upper bound on a,e,X. No official checker/submission, role/lease or old repository operation. Next: exploit the dichotomy between dominant-root and diffuse-root sources using both transfer balances; in the diffuse branch no fixed-level near-tight coverage may be assumed. No claim either branch excluded, or that prior archive was fully re-proved.
