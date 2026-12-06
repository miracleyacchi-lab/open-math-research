# Residual triples, cofactor squaring, and scattered near-tight vertices (2026-12-06 JST)

M: mathematical proof; C: finite exact regressions; O: original H2 open. Start ledger 3857e7cfe05853e2f0e6e50d472cd7d813486cc7. Exact saved H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 independently read. Compared cyclotomic-core-ceilings 0d0caf72e3b04d0d1e10af5fdd71bd3e05cde04e, common-ancestor-rigidity 67b6b265cd2f009e0008092d0e408fba25aa00b5, path-cofactor-quotients d50a4b747536bba471ed2a50f2b6ee1443ec481f, uniform-binary-quotient 94b7a45d227d479b43f410e76abc18cd7b397041, low-leaf-order-hull, periodic-path-compression, nested-power-grammar, and targeted earlier records. Source pointer, workflow, verification read; not a reproof of the entire archive or literature-priority claim. Original target unchanged. Public https://www.erdosproblems.com/1052 still OPEN. Classical context Subbarao-Warren 1966 DOI10.4153/CMB-1966-018-4. Elementary proof below; only the previously proved binary ceiling trap and chain criterion are inherited for indicated corollaries.

## 1. Exact full-source path setup

Assume exact E: (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p, a,e>=1, P distinct ordinary primes outside {2,5}. Ordinary valuation one gives two disjoint complete source forests; F(P)=prod(1+1/p)<2. Let (beta,gamma,n)=(2,5,a) or (5,2,e). X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1)=floor(X log2 5), both positive; total own charge is a-Y or e-X, hence <n. More generally all local claims apply to any complete ordinary-prime tree rooted at p0|beta^n+1, with F(tree)<2 and own charge<n.

Choose any root-to-leaf path p0,...,p_(r-1), terminal p_r=1. Rows p_i+1=beta^b_i k_i p_(i+1), k_i=gamma^c_i J_i, J_i ordinary sibling product, beta-coprime. Each k_i>=1; beta2 gives odd k_i, b_i>=1; beta5 gives even k_i>=2. Put H_i=sum_(j<i)b_j,C=(beta^n+1)/p0,D_i=C prod_(j<i)k_j. Inductively D_i p_i=beta^(n-H_i)+u_i, u0=1, and
 D_(i+1)=k_i D_i, beta^b_i u_(i+1)=D_i+u_i.
The next residual is a positive integer since H_(i+1)<n and the row equation holds. Induction gives u_i<=D_i (beta2 b>=1, beta5 k>=2), gcd(D_i,u_i)=1 by the identity, and gcd(D_i,beta)=1. All states including terminal satisfy n-H_i>=1. D_r beta^H_r=(beta^n+1)F(path)<3 beta^n, hence D_r<3 beta^n.

## 2. Two-row residual rigidity

Write D=D_i,k=k_i,x=u_i,y=u_(i+1),z=u_(i+2),b=b_i,c=b_(i+1), for two consecutive actual rows. Elimination:
 k beta^b y-beta^c z=kx-y.
If diff=kx-y is nonzero, beta^min(b,c) divides it. Since beta^b>D/y and beta^c>kD/z, obtain the sharper inequality
 **D<max(y,z/k)|kx-y|<=k max(x,y)max(y,z/k)**.
In particular D<k max(x,y,z)^2 and D<k x y^2 z (all residuals positive integers).
If diff=0, y=kx and gcd(kD,y)=1 imply k=1. D=(beta^b-1)x and gcd(D,x)=1 imply x=y=1,D=beta^b-1,b>=1. Also D|beta^(n-H_i)+1. Reducing exponent modulo b, beta^j+1<=beta^(b-1)+1<D for beta2,b>=3 or beta5,b>=1, contradiction. Thus the only algebraic exceptional D are 1,3 in binary. Five has k>=2 and no exception. This is an exact local alternative for arbitrary adjacent rows; no near-tight hypothesis.

## 3. Quantifying non-saturation everywhere on a path

For a vertex p_i let M_i=beta^(subtree own) gamma^(subtree cross)=p_i F(T_i), with T_i its complete descendant tree. Put L_i=max(0,n-H_(i+1)-log_beta M_i). Prefix path A_i={p0,...,p_i} telescopes:
 u_(i+1)=beta^(n-H_(i+1))[(1+beta^-n)F(A_i)-1].
Since ancestor labels grow at least by p_parent>=2p_child-1, the elementary path envelope F(A_i)<=(p_i+1)/(p_i-1) follows by induction. Therefore F(A_i)-1<=2/(p_i-1)<=3/p_i<6/M_i. Since beta^-H_(i+1)<=1 and 1+beta^-n<=3/2, **u_(i+1)<10 beta^L_i**. For every interior i=1,...,r-2, section2 yields
 **max(L_(i-1),L_i,L_(i+1)) >= [0.5 log_beta(D_i/k_i)-log_beta10]_+**.
For D<=3 the right side is zero. Stronger summed form, using D<k x y^2 z in the nonzero case:
 [log_beta(D_i/k_i)-4 log_beta10]_+ <= L_(i-1)+2L_i+L_(i+1).
Hence **4 sum_(i=0..r-1)L_i >= sum_(i=1..r-2)[log_beta(D_i/k_i)-4 log_beta10]_+**. No assumption any vertex is near-tight; this measures an actual necessary deficit in regions where the accumulated cofactor outgrows each new side/cross multiplier. Not a bound on total own charge of those regions.

For an integer level L>=0 call a vertex near-tight if L_i<=L, put K=10 beta^L. If three consecutive vertices are near-tight and D_i>=2K^2 at their centre i, section2 implies **D_(i+1)>D_i^2/K^2**. For ANY selected s>=1 such centres along the same path, possibly separated by arbitrary gaps, D_i is nondecreasing between them; iterating from D_i/K^2>=2 gives D_r>K^2 2^(2^s), so **s<log2 log2(3 beta^n)**. For k_i=1, already D_i> K^2 excludes such a triple. Thus consecutive near-tight rows at large cofactors need genuinely large cross/sibling growth, not merely an unbounded unary length. No upper bound on number of non-near-tight rows inferred.

## 4. Scattered near-tight vertices, not just consecutive ones

For arbitrary boundary indices 0<=i<j<=r, multiply each recurrence by beta^(H_l-H_i) and telescope:
 **beta^(H_j-H_i) u_j-u_i=sum_(l=i..j-1) beta^(H_l-H_i)D_l>=D_i**.
In particular if u_j<=K then H_j-H_i>log_beta(D_i/K). No bound on u_i, no constant cofactor or consecutive near-tight requirement.

Five: D_i>=2^(i+1) because C>=2 and all k_i>=2. Enumerate all near-tight rows i_1<...<i_s on any one path. D_(i_j+1)>=2^(j+1), let kappa=ceil(log2 K), alpha=log_5 2. Consecutive selected rows satisfy H_(i_(j+1)+1)-H_(i_j+1)>alpha(j+1-kappa). If s>kappa, sum for j=kappa,...,s-1:
 n>alpha(s-kappa)(s-kappa+1)/2.
Consequently **s<=ceil(log2 K)+sqrt(2n log2 5)** for EVERY five-source path, even with arbitrary zero-own rows and arbitrarily many side branches.

Binary: use the inherited binary full-source short-period ceiling trap (uniform-binary-quotient section3, path-cofactor-quotients section3). At a consumed positive exponent v=n-H_i-j,0<=j<b_i, the integer y is p_i at j0 or (p_i+1)/2^j otherwise; exact rounding gives y=ceil(2^v/D_i) for D_i>1, or y=2^v+1 if D_i=1. At each consumed position y is an odd prime or even. For odd D0>1 set k0=ceil(log2 D0), Delta=2D0-2^k0, take smallest j>=1 with 2^j Delta>D0; s0=k0+j<=2k0-1 and R=2^(j+1)-1<2D0. Ceiling at s0 is R, and for v=s0 mod ord_(D0 R)(2), 2^v>D0 R, it is an odd composite. Period<2D0^2. For ANY integer threshold T>=3, all rows with D_i<=T form a prefix, regardless of the cofactor after its last row. The high consumed indices v>2 bitlength(T)+2 are bounded by 2 sum D_i^2 over distinct nonunit plateaus (plus1 for unit plateau). Distinct D_i grow by >=3, so this total is <=3T^2. Remaining low indices contribute at most 2 bitlength(T)+2. Thus at most 3T^2+2 bitlength(T)+2 rows have D_i<=T; proof works for partial prefixes, not just complete root-to-leaf paths. For near-tight rows with D_i>T>K, consecutive selected rows consume >log2(T/K) own charge by boundary telescoping. As total H<n, **s<=3T^2+2 bitlength(T)+3+n/log2(T/K)** for ANY integer T>K. In particular for n>=(2K)^8 take T=floor(n^(1/4))>=n^(1/4)/2 to get
 **s<=3 sqrt(n)+(log2 n)/2+5+8n/log2 n**.
Thus fixed L gives O(n/log n) binary and O(sqrt(n)) five near-tight vertices along any path. These are vertex-count bounds, not charge bounds. If Z_L lies on one path, as in prior common-ancestor-rigidity for full binary 2L+2<=(X+c0)log2 5, full five 2L<=X, the same bounds apply to whole Z_L. No claim Z_L exhausts all vertices or carries a fixed fraction of the total charge. In particular neither this chain criterion nor the sublinear count contradicts diffuse growth.

## 5. Validation and limits

Actual Python3.13.5/SymPy1.14.0 exact integer/Fraction audit.py twice byte-identical. 126001 two-row checks (125939 nonzero,62 exceptional), including107 actual local prime-path triples,1 qualifying quadratic growth arithmetic control;89 admitted local complete trees from beta^n+1,n<=30,106 paths,213 rows;38 deficit,106 aggregate,373 boundary-spacing,42 selected-spacing,530 level,300 five count,1380 binary threshold,350 square-iteration and600 synthetic five cardinality controls;3 known exact E checks outside H2. Counters overlap. ZERO actual high-cofactor near-tight runs and ZERO nontrivial actual five cardinality cases above kappa; large-count arithmetic tested in relaxed profiles, not actual prime forests. Same-code rerun not independent full implementation; finite regressions do not prove the theorem. Local Lean/Lake absent, no new kernel acceptance. No official checker/submission, role/lease or old-repository operation. Original H2 and #1052 remain OPEN, no absolute uniform upper bound on a,e,X and no progress percentage increase. Next: turn mandatory non-saturation into charge constraints incompatible with both source balances; do not assume bounded residues, a saturation coverage property or bounded transfer.
