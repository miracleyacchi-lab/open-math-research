# Partial Laurent pencils: independent rational-pole repairs and moving-ratio H2/H3 families

2026-12-12 JST. Mathematical partial results for RECT-H2 and RECT-H3, exact official definition blob `e14cfa345c4ce68b585750a8d302e50e45d18b4e`. Neither full target is solved. No Lean, official checker or submission. No exhaustive historical priority claim. The actual partial Loewner normal deformation is the pinned dependency `partial-normal-jet-and-peeled-bridge/PROOF.md` (blob 55af2c5e4bbd2cc43b35d400b417f3aaa744590a); the two-shift bases and alternating recurrence adapt the prior full-label proof `shift-cokernel-transfer/PROOF.md`. We do not assume a general bridge max-flow equality. Sources: Friedland arXiv:0805.3777; Gesmundo, Lysikov, Steffan, *Quantum Max-flow in the Bridge Graph*, DOI 10.1007/s00031-024-09863-2, for related abstract pencils/castling. The two polynomial/rational repair constructions below are proved on actual shared-factor charts, including unequal label counts.

## 1. Definitions and sufficient theorems

In dimensions (3,b,T), q actual first/second pairs give all third-factor arms; the first p labels (p<=q) additionally have their two remaining arms at actual third factors. Put

    u=2b-q, L=q-b, v=2T-p, R=p-T,
    S=q*T+p*(b+1)-3*b*T.

Assume 0<u<L, 0<R<v, p<=q, S>=0. Thus q=2L+u, p=2R+v, and uv-LR=p-S. Set K=L-u, J=v-R. Balance u into K nonnegative lengths and R into J nonnegative lengths. This package's new theorems concern the equal-floor case:

    u=d*K+A, R=d*J+B,
    G=K-A, D=J-B, 0<A<K, 0<B<J.

The high left groups (A groups) have length d+1, low left groups (G) length d; high right groups (B) length d+1, low right groups (D) length d. The base two-shift map has kernel dimension A*D and cokernel dimension G*B. In particular A*D-G*B=p-S.

**Theorem I (arbitrary shared subset, d>=1).** Let W be any positive integer no greater than

    min(3d+1, d+1 if G<A; 2d+2 if A<=G<2A; 3d+1 if 2A<=G).

If W abstract products M_i Z N_i^T, from A by D to G by B, attain rank >=A*D-p = G*B-S, the actual partial tangent spans. For d=0 the same assertion with W=1 follows by the same argument with no assigned low group. The width-one full-label result was already proved earlier. Any rigorously attained abstract rank bound is sufficient, including the prior rank-stratified incidence bounds. The W products are realized by rational-pole repair on the two-shift kernel; we do not claim arbitrary complete moments.

**Theorem II (zero-length groups, two actual poles).** If d=0, 0<G<A<=2G and 0<D<B, let s_i be the balanced nonnegative lengths partitioning D into B-D parts and t_j those partitioning G into A-G parts. The actual partial tangent spans if

    sum_(i,j) max(0,t_j-s_i) <= S.

This includes q!=p and positive repair defects, with no free-pole budget assumption of the preceding normal-jet theorem. Sections 2--5 prove both statements.

## 2. Genuine Laurent base and projection

Use distinct nonzero nodes x_i, i=1..q, right nodes the first p. D_L,D_R denote their diagonal matrices. Work over C. Left weighted evaluation basis E_L has columns alpha_(i,g) x_i^e, -1<=e<=3s_g for group length s_g; its size sum(3s_g+2)=q. Select columns at e=3a (0<=a<s_g) for A_L. Define P=F E_L^{-1}: in each column e=3a-1, 0<=a<=s_g, F selects the group output row a. Other columns zero except final columns e=3s_g, freely assignable in low output rows. For d=0 allow BOTH columns of each zero-length low group to be free in low output rows (there is no input of these groups). The admissible chart E_L invertible is nonempty by disjoint node supports and row scaling x_i. Then PA_L=PD_L A_L=0. Actual L_-1=P D_L^-1 A_L and L_2=P D_L^2 A_L are consecutive coordinate insertions. At the disjoint chart with no extra free coefficients, [P;P D_L] has rank 2L: P pivots e=3a-1, PD_L has s_g pivots e=3a-2 for a>=1, and the extra PD_L row at the last exponent 3s_g has a nonzero entry at the first selected output by interpolation of the next ordinary power after row scaling. Its coefficient is minus the nonzero constant of the monic node polynomial. This includes s_g=0. Hence rank 2L holds on a nonempty open in all weights/free coefficients, and A_L is the actual conic kernel there.

Right evaluation basis E_R uses beta_(i,g) x_i^e, -1<=e<=3t_g-1, length t_g; size sum(3t_g+1)=p. Select columns at e=3a for Q^T (0<=a<t_g); select columns of E_R^{-T} at e=3a-1 (0<=a<=t_g) for B_R. Thus QB_R=QD_R B_R=0, stacked rank 2R, and actual R_-1,R_2 are consecutive projections. Invertibility follows on a nonempty disjoint-support Vandermonde open.

The actual conic normal deformation direction w0(x)=x^5-1/x has projected cross map T0(X)=L_-1 X R_-1^T+L_2 X R_2^T. Powers 0,1 on either side vanish. For each pair of groups, entries are Y_(i,j)=X_(i,j)+X_(i-1,j+1) with out-of-range entries zero. The alternating recurrence leaves kernel dimension [s_g-t_l]_+ and cokernel [t_l-s_g]_+. In the equal-floor case the only kernel blocks are high-left/low-right, X_(a,b)=(-1)^b Z_(g,l) at a+b=d. The only cokernel blocks are low-left/high-right, with functional sum_i(-1)^i Y_(i,d-i). This directly includes zero-length groups.

Choose W distinct nonzero poles lambda away from nodes, with distinct cubes. Put L(lambda)=P(D_L-lambda)^-1 A_L, R(lambda)=Q(D_R-lambda)^-1 B_R. The normal direction sum 1/(x-lambda) gives the negative sum of their products. Up to that global sign its induced map from ker T0 to coker T0 is sum M_lambda Z N_lambda^T, where

    M_lambda(g,l)=sum_(i=0)^d (-1)^i lambda^(3(d-i)) L(lambda)_(low g,i;high l,0),
    N_lambda(g,l)=sum_(j=0)^d (-1)^j lambda^(3(d-j)) R(lambda)_(high g,0;low l,j).

Indeed dividing x^(3a) by x-lambda leaves lambda^(3a)/(x-lambda) plus powers less than 3a. For left high inputs a<=d these polynomial powers cannot reach low output rows of F (selected insertion columns are in their own group; the free high-final column is later). For the right high output d-i the analogous polynomial powers in its own group pair to zero with low input columns of E_R^{-T}. Substituting these identities into the literal alternating kernel and cokernel evaluations factors the double sum as displayed. No independent coefficient substitution has been made.

## 3. Left repair prescriptions

For a fixed low output group the d+1 rows of its free final coefficients determine the corresponding rows of all M_lambda. Begin with disjoint left node groups and weights one on own nodes. Assign either zero, one, or two distinct low groups per high group, using different low groups globally. Turn on an extra high-group weight only at one node z in each assigned low group; the evaluation basis after row scaling is block triangular. Let f(x) be the monic polynomial of the high group's nodes. The high-group interpolant of x/(x-lambda) after multiplying each row by x is

    P_lambda(x)=(x-lambda*f(x)/f(lambda))/(x-lambda).

Its top coefficient is -lambda/f(lambda), and its off-node residual at z is lambda*f(z)/((z-lambda)*f(lambda)). Both statements follow by polynomial division and evaluation at own nodes. The assigned low group's final coefficient has this residual times an independent nonzero factor (including the inverse derivative of its node polynomial). Consequently, up to a nonzero common function of lambda, the linear prescription per high group has available functions lambda^(3i) and lambda^(3i)/(z-lambda) for 0<=i<=d and each assigned node. Supports in the final-coefficient variables for distinct high groups are disjoint.

With no assigned node these functions are independent (d+1). With one node, multiply a relation by z-lambda: coefficients of degrees 1 mod 3 force the polynomial sum of powers of lambda^3 to be zero, hence all 2d+2 coefficients vanish. With two distinct nodes, subtract z^3 times the previous quotient term from lambda^(3i)/(z-lambda). Modulo the already present powers lambda^(3i-3) this yields the two polynomial combinations lambda^(3i-1)+z lambda^(3i-2), i=1..d. The two nodes separate these powers, so the span contains every polynomial of degree <=3d. Thus its dimension is at least 3d+1. Independent rational functions admit independent evaluation on a generic W-tuple of distinct non-pole nodes (successively choose evaluations spanning the dual; deleting finitely many points does not change the span). Taking all high groups' minors, the prescription of W whole M matrices is onto on a nonempty open, with precisely the bounds in Theorem I. The fixed insertion entries may contribute affine constants; surjectivity is unaffected.

For Theorem II, d=0. The A high groups each have five nodes, the G low groups two. As A<=2G, assign one distinct low node to each high group, permitting two assigned nodes in a low group. Both low coefficient columns of F are free; change their basis to evaluations at the two own nodes. The same triangular interpolation argument now provides independent functions 1 and 1/(z-lambda) per high group, using its high final coefficient and its allocated low-node coefficient. Thus the two matrices M_1,M_2 can be prescribed independently.

Admissibility with prescribed matrices: the onto linear prescription open and stacked-rank-2L open meet in the irreducible (nodes,poles,alpha,F) space. Choose a pivot chart of the prescription map and fix the remaining free F coordinates at a point of the intersection; solve its equations rationally for the pivot coordinates. A stacked-rank minor nonzero there has nonzero rational numerator in (nodes,poles,alpha,M_i). For generic (nodes,poles,M_i) it is not identically zero in alpha. Hence after fixing generic abstract M_i and generic node/pole values, a nonempty open of freely variable alpha remains available for the diagonal completion. This is a generic prescription statement, not an assertion of arbitrary exceptional M values at a fixed P.

## 4. Right repair prescriptions and the special two-pole pencil

For d>=1, use disjoint right node groups, turning on independent beta weights only in low-group node rows into high-group columns. In a high group with monic node polynomial f_g the preceding interpolation formula applies to its first output e=0. In a low group l with monic polynomial f_l of degree 3d+1, put P_j(z)=[x^(3j)] f_l(x)/(x-z) for z among its roots. The coefficient for one beta weight at z in N_lambda(g,l) is

    lambda*f_g(z) / ((z-lambda)*f_g(lambda)*f_l'(z))
      * sum_(j=0)^d (-1)^j lambda^(3(d-j)) P_j(z).

This follows from the literal Lagrange coefficients in E_R^{-1} after row scaling. For each low node the numerator sum at lambda=z is generically nonzero: specialize that node to 1 and let the others tend to 0; f_l(x)/(x-1) tends to x^(3d), and the sum tends to (-1)^d. Hence these functions of lambda indexed by the 3d+1 low nodes have distinct simple poles at their own z (the high nodes are disjoint). They are linearly independent, so a generic W-tuple of evaluations has rank W for W<=3d+1. All high/low pairs have independent beta weights and their nonzero evaluation minors coexist on the common node/pole open. Therefore all W right matrices N_i are independently attainable, on this triangular chart, to witness any abstract repair rank in Theorem I. At d=0, W=1 the same argument applies to the singleton low group.

For d=0 and W=2 do NOT claim arbitrary independent right entries. The exact structured pair is

    N_i(g,l)=lambda_i/f_g(lambda_i) * b_(g,l)/(z_l-lambda_i),

with b_(g,l)=beta_(z_l,g)*f_g(z_l) freely assignable. There are B high groups of four nodes and D low singletons. To realize a prescribed rectangular consecutive-insertion pencil, partition D into B-D balanced lengths s_i. Let E,F0 be its two consecutive insertion matrices D -> B, on each path sending column j to row j or row j+1. Empty paths have no columns. Choose N_1=E+F0 and N_2=E+kappa F0, kappa nonzero and not 1 (e.g. 2). This is attained by the structured formula: on each path set the row ratios to a geometric progression with factor kappa and set each column ratio inverse to its E-edge row ratio. Then the entrywise multiplicative ratio N_2/N_1 is 1 on E-edges and kappa on F0-edges. Independent initial path scalings permit all column ratios distinct and outside the finitely many forbidden values of the nonconstant Möbius map z -> (z-lambda_1)/(z-lambda_2). Choose the distinct low nodes realizing these ratios. For each high group choose its monic quartic f_g to give the desired nonzero ratio (lambda_2/f_g(lambda_2))/(lambda_1/f_g(lambda_1)). This is possible by prescribing two nonzero values. Its four roots can be distinct, nonzero, disjoint from poles and every other node: after interpolation add a generic multiple of (x-lambda_1)(x-lambda_2) to a monic quartic with the given values, avoiding finitely many root and multiple-root parameter values. The multiple-root exception is finite since the derivative of the nonconstant rational function of x given by the original quartic divided by (x-lambda_1)(x-lambda_2) is not identically zero in characteristic zero. The b_(g,l) then realize N_1 exactly and N_2 follows. Zero-output rows from empty paths can use arbitrary nonzero ratios and zero weights.

The free two left matrices may be chosen so that M_1+M_2 and M_1+kappa M_2 are the two consecutive projections from A to G, with G balanced into A-G lengths t_j. This is invertible linear reparameterization because kappa!=1. After swapping the two axes of the repair, the same alternating recurrence of section 2 gives cokernel sum [t_j-s_i]_+. Thus the desired repair rank is attained by actual right factors and abstract left choices. In both theorems we use these specializations only to show a nonzero rank minor in the joint right/abstract-left parameter space; consequently generic fixed abstract M_i give that rank on a nonempty right open. The left prescription/admissibility argument can be used with these generic matrices. No exceptional M_i is required to satisfy stacked rank.

## 5. Diagonal completion and lifting

The remaining repair kernel in Z coordinates has dimension k0<=p by the stated rank gates and A*D-G*B=p-S. Its actual diagonal detector is row i of the high-left weight matrix alpha paired with column i of Z E_det^T, where for 1<=i<=p

    E_det(i,l)=sum_(j=0)^d (-1)^j x_i^(3(d-j)) B_R(i,low l,j).

This p-by-D array has full column rank on a nonempty open. At the disjoint right chart every low column is supported on its own group. At one node 1 in that group, let the other nodes tend to 0: its cardinal polynomial after row scaling tends to x^(3d), so the detector there tends to (-1)^d. The nonzero minor conditions for the separate groups coexist. The case d=0 is immediate. Intersect this open with the projected repair rank open.

For fixed generic M_i and poles, the right family of residual subspaces S0 embedded by Z->Z E_det^T in C^A tensor C^p is equivariant under simultaneous permutations of the p shared nodes and beta rows; actual N_i unchanged, E_det rows permuted. On one generic open all subset support-intersection dimensions f(I)=dim(S0 intersect matrices supported on columns I) attain their minima. Equivariance makes these depend only on |I|. By intersection/sum containment f is supermodular, hence convex as a function of |I|, so f(I)<=|I|k0/p<=|I|. The spaces of scalar tests on the respective columns have sum dimension at least k0-p+|I| on any nonempty I. Adjoin a common dummy space of dimension p-k0 and apply linear Hall/Rado to choose one test per column (induct on a proper tight subset, otherwise quotient by a selected line; the strict inequalities persist). Their projections span S0*. These tests are exactly freely chosen alpha rows at the p common labels. The resulting full-rank condition is open in all q left weights. Intersect with the generic left admissibility open of section 3 for the same nodes, choosing extra q-p left nodes generically. Thus a single actual tuple has ker T0 intersect ker(pi T1) intersect ker(diag)=0.

Here T1 is the actual pole perturbation cross map and pi the fixed alternating cokernel projection. At eta!=0, (T0+eta T1)X=0 implies pi T1 X=0. The stack of T0+eta T1, pi T1 and the diagonal is injective at eta=0, so a nonzero maximal minor persists at some finite nonzero eta. The extra equations are then implied by the actual cross equation. Finally the pinned partial normal-jet argument applies with actual first vectors (1,x,x^2+epsilon*w(x)), w(x)=x^5-1/x+eta*sum 1/(x-lambda). At epsilon!=0 the extra cross equation is implied by the true quotient equations, and their augmented system at epsilon=0 is injective. A nonzero maximal minor persists at some finite nonzero epsilon. This is a genuine partial tangent witness. No infinitesimal tensor or unproved generic independence assertion is used.

## 6. Two unbounded moving-ratio families

For every n>=1, H2:

    b=42n+12, c=56n+18, r=72n+21, h=12n+3, j=8n+1.

The strict inequalities hold and sigma=r(b+c+1)-3bc=6n+3, strictly below b+c+1. Let q=r; split third space into blocks (T1,P1)=(b+1,b+h), (T2,P2)=(14n+5,18n+6). Each sees all q third arms and its own P_i full labels. Slacks 0 and 6n+3. For the first use the pinned actual partial-pole theorem with H=3 and complementary incidence bound from `rank-stratified-incidence-bridge-and-residue-tails`. The parameters are u=12n+3,L=30n+9,R=12n+2,v=30n+11,k=3u-L=6n,N=3R-v=6n-5. Conditions 5u<=q, 2R<v, N>0 hold. For any dual rank z<=min(u,N), the fixed dual-matrix codimension C(k,R,3z) is >=3kz-max(0,k+3z-R)^2/4, by completing the square in the integer rank variable, or taking t>=0. As k+N<=R and 3k>=u+N, this is >=3kz-z^2>=z(u+N-z). Thus complementary bridge is onto; actual partial theorem fills the first block. No asymptotic estimate.

In the second block u,L remain; R=4n+1,v=10n+4. For Theorem II A=12n+3,G=6n+3,B=4n+1,D=2n+2. We have 0<G<A<=2G and D<B. The left projection lengths are G distributed in 6n parts, three length2, others1. Right insertion lengths distribute 2n+2 in 2n-1 parts; for n=1,2 all are at least2, and for n>=3 three are length2 and 2n-4 length1. Hence repair cokernel is zero for n<=2 and 6n-12 otherwise, <=6n+3. Theorem II fills the second block. Each local full-rank minor is nonzero on the globally unrestricted first/second factor space with third supports fixed, since individual specializations are only rank witnesses, not simultaneous constraints. Their product is nonzero, and the full tangent splits into these third components. This proves grank_C(3,42n+12,56n+18)=72n+21. Here j/h -> 2/3, genuinely outside the preceding fixed-j tail for sufficiently large n. The family may overlap other archived constructions; no all-history novelty claim.

For every n>=1, H3 at a=4:

    b=63n+4, c=133n+10, r=171n+10, h=18n+1, j=16n, q0=108n+7.

Strict H3 holds and global sigma=48n, strictly below b+c+2. Two copies of (T1,P1)=(b+1,b+h) and one of (T2,P2)=(7n,9n) give width c and count r. For a fixed third block use q0 radial labels (including all its owners) on a 3D first subspace, and b-1 other radial labels on the fourth coordinate line; q0+b-1=r. Core slacks 0 and 10n. First-block parameters u=18n+1,L=45n+3,R=18n,v=45n+5,k=9n,N=9n-5. Again 5u<=q0, 2R<v, N>0, k+N<=R,3k>=u+N, so the exact same incidence argument fills the core. Residual R=2n,v=5n,A=18n+1,G=9n+1,B=2n,D=n. The left projection lengths in 9n groups have one length2 and the rest1; right insertion lengths in n groups are all1. Cokernel n<=10n, so Theorem II fills the residual core. On the fourth line b-1 independent second factors span a hyperplane; the owners' true first-axis variations in that line fill its one-dimensional quotient tensored with the third block since P_i>=T_i. For each block its local minors coexist on the common allowed parameter space; across different blocks their individual first-support assignments merely witness nonzero minors on the same globally unrestricted first/second space. Hence grank_C(4,63n+4,133n+10)=171n+10.

## 7. Exact bounded witness and limits

In both infinite families and any successful global gluing, full actual tangent gives a nonzero abc-row minor of total degree<=2abc in the true factor coordinates. The elementary iterated univariate root bound gives a point in {0,...,2abc} for each coordinate where the minor is nonzero, fixing the bounded integer factors BEFORE forall complex T in the official statement. The tangent dimension bound and dominance give generic rank equality. This is not a full H2 or H3 proof. Theorems I and II still have restrictions (especially unequal floors and zero-floor A>2G), and the arbitrary bridge rank problem is not asserted solved. Only the pinned paper-level mathematical lemmas are used; no Lean verification or official submission. All numerical checks are controls, not a premise of the unbounded claims. The named comparison excludes other archived proofs, including stronger older mixed-stride and adaptive-bundle gates; it is not an overall progress measure.
