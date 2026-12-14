# Leaf-path charge contraction and polynomial five-source bound
2026-12-14 JST. M/C/O (paper proof and finite checks, no official closure). Base 0e0135bf8371d49a09f547d105300f3a95c8e613. Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and its R2.H1/R2.H2 children. Public parent, children, R1 alternatives and 8|e sibling read; PR169273 merged reduction only. Inherit exact cancellation from ledger K05-K06 and ../all-length-fibonacci-20261209/PROOF.md and ../paired-prefix-defect-20261209/PROOF.md. Targeted priority review only.

## 1. Leaf-path estimate
For UPN, ordinary odd primes have unique supply and ordinary child q|p+1 satisfies p>=2q-1. Take a complete ordinary source forest S supplied by beta^N+1, beta prime, N>=1, H=sum_S v_beta(p+1), Z=N-H>=0, F(S)=prod(1+1/p)<2, L>=1 leaves. This includes the entire forest of a divisor packet beta^b+1 of the source when retained with its actual root trees and foreign factors. H=0 is trivial. Partition into L vertex-disjoint paths by choosing a child at each internal vertex. Increasing labels on each path have p_next-1>=2(p-1).
Sort all labels increasingly. At prefix i write h=v_beta(p+1), M=(p+1)/beta^h, z=Z+sum previous h, Q=remaining foreign supply times frontier root product, delta=Q-beta^z. Exact cancellation gives Q/beta^z=(1+beta^-N)F(remaining)>1, M|Q, delta_next=beta^h delta-Q/M. Thus delta+M delta_next>0 and beta^min(z,h) divides it. Stop after last positive h; trailing zero rows do not affect N.
Each remaining path has sum 1/(q+1)<=2/(p-1)<=4/(p+1) for smallest remaining p. Consequently F(remaining)-1<=8L/(p+1), delta<=8L beta^z/(p+1)+2 beta^(z-N). Since z<N, beta>=3 gives correction<=2delta/3; beta=2,N-z>=2 gives correction<=delta/2; beta=2,N-z=1 is the final row, h=1, delta_next=1, M delta=(Q+M)/2<=Q<=3 beta^z. Hence
    M delta <=24 L beta^(z-h). (1)
Let A be earlier own charge along p's selected path. Those vertices lie in complete child subtrees T of p. Exact cancellation gives product(child roots)*F(T)=beta^H(T) times a positive integer of foreign factors. Thus 2M>=beta^A. From (1), delta>=1,
    h <= Z+sum(previous h outside p's path)+floor(log_beta(48 L)). (2)
Zero rows also satisfy (2). One leaf gives H<=r(Z+floor(log_beta 48)), r=number of vertices, unrestricted depth and multipliers.

## 2. Literal H2: two leaves in five-source
Exact E with single repeated odd prime 5. X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1), e=X+H(D5), 1<2^(Y+1)/5^X<2, X>=1, Y=floor(X log2 5)<=a. Write e=b*m, b=2^v2(e), m odd. e>=41, 8 not|e imply b=1,2,4 and m>1. Factors 5^b+1 and Q=(5^e+1)/(5^b+1) have disjoint ordinary root trees by unique supply, both nonempty (base has odd factor >1, Q odd>1 and coprime to5). If L5<=2 both forests are single paths. Base paths in increasing order are [3], [7,13], [79,157,313]; own and dyadic charges (H0,Y0)=(0,2),(0,4),(1,6). Every quotient row has h<=X+H0+2 by (2) and there are <=Y-Y0 rows. Therefore
 b=1: e<=X+(Y-2)(X+2)
 b=2: e<=X+(Y-4)(X+2)
 b=4: e<=X+1+(Y-6)(X+3).
In particular e<=(log2 5)X^2+O(X), e<=(a+1)^2/log2 5+O(a). Divergent e at L5=2 forces liminf X/sqrt(e)>=1/sqrt(log2 5); e/a^2->infinity forces L5>=3. Ledger K08-K09 imply the restriction holds at total L<=5. No absolute a or L bound.

## 3. Moving odd hubs and 8|e sibling
For any odd hub beta, N=b*m, b dyadic, m odd>1, assume both base and quotient packets have nonempty ordinary forests and total L<=2. Both paths. Own and dyadic row charges H0,H1,U0,U1, U=U0+U1. Z0=b-H0 and Z1=N-b-H1 are positive: H0>=b would force F0>=4/(1+beta^-b)>2 since source and a row supply 2; H1>=N-b would force F1>2 since quotient<beta^(N-b) and foreign product>=2. So Z0<=Z=Z0+Z1. Apply (2) to base packet, then full forest, with D=floor(log_beta 96):
 H0<=U0(Z+D), H1<=U1(Z+H0+D),
 N<=Z+(Z+D)(U+U0 U1)<=Z+(Z+D)(U+U^2/4). (3)
No cap on dyadic layer, hub count, hub values, other exponents or path lengths. Single-five case gives e<=X+(X+2)(Y+Y^2/4) including 8|e with oddpart e>1. Pure dyadic e not covered by (3).

## 4. Strict two-path contraction for arbitrary exponent
For L<=2 add empty path if necessary. Put C=max(2,ceil(log_beta(24L))), v=z+2C+2, m=1+log_beta M, d=C+1+log_beta delta. From (1), h+m+d<=v; h<=z+C and positive adjacent congruence give h_i<=max(d_i,m_i+d_next) when next row retained. Subtree inequality implies m>=A.
Let c=Z+2C+2, x=c+A,y=c+B for accumulated charges on paths. Updating own u with other t, h<=t, loss l=t-h>=d+(m-(u-c)). Adjacent inequality gives t-u<=2l_i+l_next: if h<=d then t<=2l; else h<=m+d_next<=u+l_i+l_next.
Set phi=(1+sqrt5)/2, W=max(x,y)+min(x,y)/phi, D_i=phi W_i-W_next. For updating larger, smaller overtaking, smaller not overtaking, D_i=(u-t)/phi+l, l, l/phi+(1-1/phi)u respectively. Hence D_i>=l_i/phi>=0. With next row gap g_i=|x-y|<=phi(2D_i+D_next), by adjacent inequality for smaller update and D_i>=g_i/phi for larger update. Since g_next>=h-g_i>=(x+y)/2-3g_i/2-l_i,
 W_i/2<=(x+y)/2<=phi(4D_i+3.5D_next+D_(i+2)).
The weighted deficit phi^2 D_i+phi D_next+D_(i+2)>=2phi/7 times the parenthesized expression. Thus W_(i+3)<=(phi^3-1/7)W_i.
For r' retained rows, k=floor(r'/3), s=r' mod3, W0=phi*c, W>=phi(x+y)/2:
 N+2C+2+c<=2c phi^s (phi^3-1/7)^k. (4)
lambda=(phi^3-1/7)^(1/3) approx1.59963674496<phi. Five source L5<=2 has r'<=Y, C<=3, e=O((X+1)5^[(log2 lambda) X]), log2 lambda approx0.6777443265 vs previous log2 phi approx0.6942419136. Polynomial bound stronger when applicable. Local intervals of full sorted forest with only two active paths also contract using all prior charge in c; no forced long intervals or higher-L contraction.

## 5. Verification and limits
Local full Python and independent Node BigInt each executed twice with identical results: 302026 feasible integer triples, 308442 row-loss checks, 4 actual source forests from 5 known UPNs, 9 actual rows/subtree/adjacent checks, 3 base packets, 4840 abstract budget profiles. Full local proof SHA256 1c9751cc157e20f3d20a6a06b8a4b49a2c8e9a94205d24451d6eb69319cb03b6, Python 682ec50340495ea55e76d2dba5c73f8d8a3668d37a95f0b8db027d60a3a0d6b5, full JS 074721973f96392bca6c171a7488d5cb75968f755b827c8750f537a754081bca. Compact replay.js in this package reproduces abstract triple, row-loss, base packet and budget checks; not byte-identical to local full replay. Synthetic controls not actual H2 solutions; no large-e two-leaf example tested. Elementary proof; no external analytic theorem. Public parent/children and sibling open; brief read, targeted PR search only, authenticated lease, full tree, full archive/priority and precise effort audit incomplete. No Lean/kernel/official checker, submissions or new official closures. L5>=3, a divergence even at L5=2, general fixed-e and unbounded-X remain open.
