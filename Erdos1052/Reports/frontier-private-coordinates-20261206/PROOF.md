# Private-prime coordinate packing for arbitrary disjoint cut blocks (2026-12-06)

Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Exact H2 saved blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 read. This is paper mathematics, not a proof of H2 or a kernel-checked formalization of the forest argument. Compare frontier-residual-rank, dual-residual-ratios, residual-product-packing and internal-cofactor-intervals. No literature priority claim.

## Setting and exact updates
Assume E: (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p, with distinct ordinary primes P outside {2,5}, e>=41. Each ordinary prime has exactly one supplier, by its valuation in E, and children decrease. Thus the ordinary prime forest splits into disjoint sources. Let beta=2/5, gamma=7-beta, n=a/e, D its complete source forest. H(A)=sum v_beta(p+1), W(A)=sum v_gamma(p+1), F(A)=prod (p+1)/p. For ancestor-closed A let R(A) be the remaining root product, c=v_gamma(beta^n+1), M(A)=gamma^(c+W(A))R(A), v(A)=n-H(A), u(A)=M(A)-beta^v(A). Exact cancellation gives beta^H(A)M(A)=(beta^n+1)F(A). Write X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1). E implies H(D2)=a-Y,H(D5)=e-X; Y>=1 since the five source has an ordinary root, X>=1 since (1+2^-a)F(D2)=5^X/2^Y>1. The other source identity gives 2^Y<5^X<2^(Y+1). Hence all v>=1, u>0, gcd(u,M)=gcd(u,beta)=1.

Fix A0, M=M(A0), u=u(A0), R0=R(A0). Choose ANY r>=2 nonempty pairwise disjoint blocks B_i in D minus A0 such that A_i=A0 union B_i is ancestor-closed. They need not be connected or singleton. Write F(B_i)=s_i/t_i reduced, b_i=H(B_i), c_i=W(B_i). By unique supply, t_i is exactly the product of initial remaining roots consumed in B_i: all other ordinary factors cancel or are unconsumed child roots in the numerator. Hence each t_i>1, squarefree, divides R0, and the t_i are pairwise coprime. Pick any prime p_i|t_i. Each p_i divides M once. The update is
 z_i=beta^b_i u(A_i)=u+M(s_i-t_i)/t_i.
Let G be any positive divisor of M/prod t_i. This G need not divide the original source beta^n+1. All z_i=u mod G. Since p_i||M and gcd(s_i-t_i,t_i)=1, z_i/u is not 1 mod p_i, but every z_j/u for j!=i is 1 mod p_i. The rational ratios have denominators coprime to every p_i.

## Private-coordinate injection and fixed-degree packing
For each coordinate j where z_j/u is nonzero mod p_j, let o_j be its order, >=2, and choose integer box limit L_j<o_j. If the coordinate is zero, allow any finite L_j>=0. All products prod (z_i/u)^m_i for 0<=m_i<=L_i are distinct: equality at a nonzero private prime forces o_j|(m_j-m'_j), and equality at a zero private prime forces equality of that exponent by valuation. This applies in particular to the binary box L_i=1. It does not assert unbounded multiplicative independence.

Fix degree d=sum m_i. E_d is its box slice, N_d=|E_d|, H_m=sum b_i m_i, P_m=prod u(A_i)^m_i, K_d=max P_m, W_d=max H_m-min H_m. The integers beta^H_m P_m are distinct by the injection and their common denominator u^d. They are all congruent to u^d mod G. Sort by H_m. For every consecutive pair with gap j=H_m'-H_m>=0, the integer beta^j P_m'-P_m is nonzero and divisible by G. Positivity bounds its absolute value by beta^j K_d. Thus G<=beta^j K_d. Multiplication and telescoping prove
 **G^(N_d-1)<=K_d^(N_d-1) beta^W_d** (F), N_d>=2.
No factor 2, source order, rank hypothesis, or bound on forest complexity is needed. For a binary box N_d=binom(r,d), K_d is the product of the d largest residuals, W_d the sum of the d largest b_i minus the sum of the d smallest. W_d<=H(D)<n. For general boxes N_d is the coefficient of x^d in prod(1+x+...+x^L_i), W_d<=max L_i H(D). Fixed degree is essential.

Conditional exponent cap: G>=beta^(delta*n)/C, K_d<=C' beta^(theta*n), W_d<=n and delta>theta+1/(N_d-1), C,C'>=1, imply n<=log_beta(CC')/(delta-theta-1/(N_d-1)). In particular r=8,d=4,G>=beta^(n/10), all eight residuals<=beta^(n/100) are incompatible for every n>0 since 1/10>4/100+1/69. This is not a proof those blocks exist in every large solution.

## Reduced dual residuals
For complete D put H0=H(D), W0=W(D), k=c+W0, t=gamma^k-beta^(n-H0)>0. At any A set h=H0-H(A),w=W0-W(A), V=beta^h gamma^w, Delta=V-R(A). Delta>0 for nonempty remaining forest because V/R(A)=F(D minus A)>1. Direct substitution gives u(A)+gamma^(k-w)Delta=beta^h t. Therefore g(A)=gcd(u(A),Delta) divides t (u is beta-coprime), and gcd(g(A),M(A))=1. For A_i write g_i, y_i=u(A_i)/g_i, x_i=Delta(A_i)/g_i. Because r>=2 and blocks disjoint, all complements here are nonempty.

On E_d group by g_m=prod g_i^m_i. C_d=#groups<=min(N_d,tau(t^d)). In one group the integers beta^H_m prod y_i^m_i are distinct, since multiplication by the common g_m restores the injection; congruence holds after canceling this unit mod G (G divides M(A_i)). With K_y=max prod y_i^m_i, apply the same adjacent-gap proof per group and multiply: the sum of within-group spans is at most C_d W_d. Thus
 **G^(N_d-C_d)<=K_y^(N_d-C_d) beta^(C_d W_d)** (R).
Nontrivial for N_d>C_d. At fixed X, t is fixed in each source (t2=5^X-2^Y,t5=2^(Y+1)-5^X; Y determined by X), hence the group bound for each fixed d is independent of n and r. For unbounded X the actual group count can grow and is not capped. Formula (R) gives a conditional exponent cap replacing 1/(N_d-1) above by C_d/(N_d-C_d).

## Reverse packing
At A0 put D0=V0-R0. The reverse exact update is
 beta^b_i gamma^c_i Delta(A_i)=D0-R0(s_i-t_i)/t_i.
Indeed remaining R is changed by F(B_i)/(beta^b_i gamma^c_i) and V by the inverse smooth multiplier. D0 is a unit at every remaining ordinary root (V0 is smooth). The reverse ratios have the same private-prime property and binary product injection. Let G_R divide R0/prod t_i, which divides every remaining R(A_i). Group a fixed degree d binary slice by J_m=sum c_i m_i and g_m. C'_d<=min(N_d,(max J_m-min J_m+1)tau(t^d)). After canceling the common gamma power and g_m, both units modulo G_R, the integers beta^H_m prod x_i^m_i are distinct and congruent. Thus
 **G_R^(N_d-C'_d)<=K_x^(N_d-C'_d) beta^(C'_d W_d)** (RR),
where K_x=max prod x_i^m_i. Omitting gcd grouping gives the raw reverse bound. Under fixed X the gamma-charge sum is at most X for binary and Y<3X for five source, so fixed-degree grouping is uniformly bounded. No such cap assumed for unbounded X.

## Scope and verification
Both bounded-X and unbounded-X arbitrary escaping sequences remain open. None of these proofs guarantees a protected modulus with cheap reduced-residual products; all such products may be large, or there may not be enough disjoint blocks. No absolute a,e,X cap and no progress-percentage increase. The next obligation is to force favourable blocks or contradict unrestricted high-cost regimes using both source equations, not to assume a bound on residuals. The algebraic nontrivial-gap test is synthetic (not actual prime charges). Finite tests are not the proof.

Local complete proof Git blob e645bdb6b71d09d4868011286ed9dd592de69e18; local primary audit.py blob 7f9f6ec603ce3c9ebe99f85d8aa65873fefffd46; Python 3.13.5 / SymPy 1.14.0. Actual primary and independent scripts each run twice, byte-identical results. Primary actual local source/forest fixtures (not global H2): 8 sources, 43 frontiers, 388 disjoint block pairs of which 313 nonsingleton, 25752 private products (including synthetic controls). Independent code uses direct subset combinations, pairwise cross multiplication and all-pair gaps rather than sorted adjacency, synthetic arithmetic only. Full output files here. Lean/Lake absent locally; arithmetic helpers are candidates until the exact push workflow succeeds. Full forest proof not formalized. No official checker, submission, role/lease or old-repo operation.

Prior literature context: Subbarao-Warren, 1966, DOI 10.4153/CMB-1966-018-4; Graham, 1989, Unitary perfect numbers with squarefree odd part. Neither gives the required H2 cap. Public #1052 search index OPEN, direct problem-page fetch unavailable this turn.
