# Adaptive forest-gap certificates — 2026-12-03 (M/C/O)
Original H2 is OPEN. Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Starting shared ledger blob 712acf203d3d0911fb9752bed7880e770dab355e; source 415f59307cc1fdff4b94a752a5bb85cc0a4c4b44; VERIFICATION.md bcec3ec0a1c0ed584594f683baf2ca583a594cfb. Prior alphabet-localization RUN.sh replayed; previous forced_parent results used as inputs.

## Complete adaptive enumeration (M)
Let S be a finite downward-closed ordinary-prime forest, unique parent and squarefree ordinary child factors, all primes 1 mod 3, total charge sum v5(p+1)<=T. For F(S)=prod(1+1/p) in [L,U], 1<L<=U<2, take an increasing prefix of product f<L, r frontier roots, w charge consumed. Its next smallest vertex p must satisfy
p+1 <= (2r+2(T-w)+8/3)*L/(L-f).
Every remaining vertex is above an external parent of a prefix root or a new leaf. Each ascending path from q contributes at most (q+1)/(q-1), by q_next-1>=2(q-1) and telescoping. There are at most r frontier paths, at most T-w new mixed leaves, and the pure leaves have distinct odd exponents h in 2^h-1; their reciprocal weights 2/(ell+1) sum to <=8/(3(p+1)). Product(1-x_i)>=1-sum x_i proves the bound; if the weight sum bound is >=1, p+1<=2r+2(T-w)+8/3 already. Enumerate every p=2^h5^v prod(C)-1 in the derived interval, C any subset of frontier including empty, 0<=v<=T-w, h>=1, h+v odd. All children must be frontier roots by unique supply. Discard composites, forbidden labels, F_new>U; update frontier and charge. Start empty. A finite fully closed search with all visited f<L excludes every actual finite forest in [L,U], regardless of depth, branching, or prime size. General termination is not asserted.

## Six closed certificates (C)
|T|center|radius|additional forbidden|states|candidate labels|max derived cap|
|--:|--|--|--|--:|--:|--:|
|1|5/4|2^-40|none|354|1656|526389153542|
|4|625/512|2^-40|7,13|79|133|629|
|8|390625/262144|2^-40|7,13|15|21|93|
|11|48828125/33554432|2^-40|7,13|24|34|147|
|2|75/64|2^-19|79,157,313|37|112|1661|
|3|375/256|2^-19|79,157,313|103|290|2037|

Actual local DFS: 612 states, 2246 candidate labels, 281 terminal states, 1468 composite rejections, 172 other rejections, 606 accepted transitions; max depth 22. Independent integer BFS enumerates masks and all powers of two, exact trial division by separately sieved primes through 725526, asserts bounds rather than imposing cutoff, matches EVERY state and transition. All six target intervals closed. Exact arithmetic only. RUN.sh: ALL_ADAPTIVE_FOREST_GAP_CERTIFICATES_REPRODUCED; SHA256 and ZIP checks passed. Full original proof, both executed Python sources, full trees and independent JSON: local ZIP erdos1052_charge_one_branch_20261203.zip, SHA256 c334e909ef521344e241717122ff41a1e1f4cafdb5bfc914531a88b06a3c2f20. This public entry is a condensed report, not publication of that full ZIP.

## Application (M/C)
For a=b*u, b=2^t, v|u, C_v=Phi_(2v)(2^b), H_v=sum h, T_v=v5(C_v)+sum w. F(S_v)=2^H_v 5^T_v/C_v and sum T_v=X by complete disjoint ordinary supply. For nonbase v>1 let d=b*v/rad(v), x=2^-d, sigma=x/(1-x^2). Mobius formula gives A=C_v/2^(b phi(v)) in [1-sigma,1/(1-sigma)] and same for 1/A: all distinct odd subset exponents have total x^n<=sigma. Write Z(T)=5^T/2^floor(log2(5^T)). For 1<=T<=11 and d>=42, Z lies at distance >=2^-25 from endpoints 1,2, so integer exponent uniquely gives F(S_v)=Z(T)/A, within 2 sigma/(1-sigma)<4x<=2^-40. For T=1 alone d>=41 suffices, using (5/4)*sigma/(1-sigma)<2x. A complete packet without 3 has all p=1 mod3. Thus T=1 and 3 absent implies d<=40, an all-size absolute local upper bound.

Original high-dyadic H2 t>=20, 4|a, base C1 supplies sole 2 mod3 root beta, which supplies 3 in S1, so e even; other packets 3-free and F<3/2. Z(2),Z(3),Z(5),Z(6),Z(9)>3/2 by >2^-40. When e=2 mod4, D5 contains 13->7; certificates exclude T=4,8,11 and T=1 already excluded. Every positive nonbase charge >=7. When e=4 mod8, every positive nonbase charge >=4, no T=1 exception.

Base for e=4 mod8: prior T1>=2. beta is true root, ord_beta(2)=2^(t+1), beta>2^21. Remove beta and 3, leaving closed 3-free forest S' with sum w<=T1, forbidden 79,157,313 (fixed D5 chain). For T1=2,3,4, integer exponent gives F(S1)=Z(T1)/(1+2^-b). T1=4 gives F<4/3 impossible. T1=2,3 gives F(S')=(3/4)Z(T1)/[(1+2^-b)(1+1/beta)] within 2^-19 below R=75/64 or375/256. Last two certificates exclude both. Hence T1>=5. For e=2 mod4 retain T1>=2.

Let B count positively charged nonbase factors. Then X>=2+7B for e=2 mod4 and X>=5+4B for e=4 mod8. Prior forced_parent result Omega(u)<=2B and 2^omega(u)-1<=B gives improved upper bounds on multiplicity and distinct factors in terms of X. No new absolute cap on X,t,q, no H2 solution. Larger-charge exploratory runs (T=4 unrestricted, T=7 forbidding 7/13) had unresolved near-target states, not claimed closed. No Lean kernel acceptance, no official submission, no assignment changes.
