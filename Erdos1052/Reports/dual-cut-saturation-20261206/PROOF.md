# Dual-cut residue and near-saturation concentration (2026-12-06 JST)

M/C/O: mathematical proof and exact finite tests; H2 open. Start ledger e49f60afd322cc510979ea639dd74371e73256fb. Consulted ledger headings and targeted prior records: bivariate-log-profile (6275e4a6bf3fe2366e1ef0a7a9366b1782973560), reverse-charge-coefficient (971a729a95185d025b81c26255c16153b406c6ba), weighted-order-mass (40167e39d04a8bb566282aba2f7e6ede34807ba8), cumulative-charge-frontier, protected-three-cut, localized-cofactor-carry, local-quotient-charge. Not an archive-wide line-by-line reproof or priority claim. Graham (1989), pp.318–319, https://www.fq.math.ca/Scanned/27-5/graham.pdf, motivates ascending-path estimates; Subbarao–Warren (1966), DOI 10.4153/CMB-1966-018-4, is background.

## Setting
Exact E: (2^a+1)(5^e+1) product_(p in P)(p+1)=2^(a+1)5^e product_(p in P)p, a,e>=1, P distinct primes outside {2,5}. Ordinary valuation one gives unique supplier and disjoint complete ordinary forests D2,D5. X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1); 2^Y<5^X<2^(Y+1), sum_D2 v2(p+1)=a-Y, sum_D5 v5(p+1)=e-X. Hence X,Y positive. F(U)=product_(p in U)(1+1/p), F(P)<2.

Take (beta,gamma,n)=(2,5,a) or (5,2,e), b_v=v_beta(v+1), c_v=v_gamma(v+1), T_v the complete descendant subtree, H_v=sum_Tv b, W_v=sum_Tv c, M_v=beta^H_v gamma^W_v=v F(T_v), t_v=sum b on root-to-v path including v. M_parent>=2 M_child because local multiplier is even and other child masses >=1. S is any union of complete root trees from one actual source. More generally all proofs work for any distinct-label complete ordinary forest with root product dividing beta^n+1, F(S)<2 and sum_S b<n.

## Arbitrary ancestor cut
For nonempty ancestor-closed A subset S, I=S minus A, root products R_S,R_I (empty product 1), H_A=sum_A b, W_A=sum_A c, C=(beta^n+1)/R_S, d=n-H_A>=1, m=C gamma^W_A, cancellation gives R_S F(A)=beta^H_A gamma^W_A R_I. Positive integer delta=m R_I-beta^d=beta^(-H_A)+beta^d(1+beta^(-n))(F(A)-1). Since R_I odd, delta=m-beta^d mod 2m. Let rho be least positive residue modulo 2m; delta>=rho. For beta2 H_A>=1, rho>=1. For beta5 C=2 mod4 and W_A>=1, so 4|m and rho=3 mod4, hence rho>=3.

B=terminal vertices of A (no child in A). Partition A into disjoint ascending paths starting from distinct B by choosing one A-child per internal vertex. M doubles at least, p=M_p/F(T_p)>M_p/2, so sum_A 1/p<4 sum_B 1/M_v. F(A)-1<=F(A)log F(A)<2 sum_A 1/p. Consequently
**sum_B 1/M_v > (rho-beta^(-H_A))/(8(1+beta^(-n)) beta^(n-H_A)) > or >= kappa_beta beta^(H_A-n)**,
where the final result is strict sum_B 1/M_v>kappa_beta beta^(H_A-n), kappa_2=1/24 and kappa_5=5/24 (n>=1). Arbitrary cofactor C, no bound on exponent, depth, width, transfer or root count.

## Single path
For A=root-to-v path, H_A=t_v. Ascending p_i>=2^i(v-1)+1 gives finite telescoping F(A)-1<2/(v-1). Hence (v-1)(rho beta^t_v-1)<2(beta^n+1). Since M_v<2v, M_v<16*2^(a-t_v) in binary, so t_v+log2 M_v<a+4. In five M_v<5*5^(e-t_v), so t_v+H_v+floor(W_v log_5 2)<=e; denominator rho*5^t-1>=2*5^t implies M_v<2*5^d+4<=5*5^d. If rho>=7 and d=e-t_v>=2, denominator>=6*5^t gives M_v<2+(2/3)(5^d+1)<5^d and integer bound <=e-1. Earlier protected-three binary cuts can be stronger under their own hypotheses.

## Near-saturation concentration
For integer L>=0 let Z={v:t_v+log_beta M_v>=n-L}, A_L its ancestor closure. B=deepest positive-b vertices in Z. For every zero-b near-tight vertex with positive-b ancestor, nearest such ancestor u has t_u=t_v, M_u>=M_v, hence u also in Z. If B empty, H_(A_L)=0; otherwise A=ancestor closure B has H_A=H_(A_L). Choose v_* maximizing t over B, J=root-to-v_* path, D=H_A-t_* = sum_(A_L minus J)b. B antichain, b_v>=1 for v in B, so |B|<=D+1. Each v in B has 1/M_v<=beta^(t_v-n+L)<=beta^(t_*-n+L). Apply cut bound to A:
**beta^D < kappa_beta^(-1)|B| beta^L <= kappa_beta^(-1)(D+1) beta^L.**
Thus D<=2L+7 binary and D<=2L+1 five: at D=2L+8, 2^(L+8)>24(2L+9); at D=2L+2, 5^(L+2)>(24/5)(2L+3), both by induction on L and increasing beta^D/(D+1). If B empty choose empty path or any path if S nonempty. Positive near-tight frontier width <=2L+8 or 2L+2. At L=0 off-path own charge <=7 or <=1, respectively. Residue-dependent inequality permits stronger local bounds. No claim that the whole forest is near-tight, or that J length or complementary charge is bounded.

## Validation and remaining gap
Python/SymPy exact arithmetic audit executed twice, byte-identical: 71 admitted local forest subsets of beta^n+1 for n<=24, <=14 distinct labels; 366 ancestor cuts, 197 single path cuts, 114 stronger five cuts, 1088 near-saturation threshold checks, 285 positive-frontier cases, 3 nonempty L=0 cases, 2002 arithmetic cutoff checks, 3 known exact E controls outside H2. Local fixtures may fail global E, counts overlap; finite tests not proof of general finiteness. See audit.py and verification.json. Local lean/lake unavailable. No new kernel acceptance; original H2 and #1052 open, no absolute a,e,X cap or completion percentage increase. Next obligation is to control the nonsaturated complementary region or force incompatible near-tight paths unconditionally. No official submission, assignment or old repository change.
