# Arbitrary multiple marks: prime-value tree polynomial, resultant budget and all-threshold transfer bound
2026-12-15 JST. Continuation of exact single-five odd-a H2. New: remove the one-mark-per-tree restriction, using a polynomial with a common block scale chosen independently in each tree; no upper bound on its degree or number/location of marks. Additionally, an elementary source-wide threshold cut yields an explicit exponential cap on e in X alone and polynomial caps when the number of distinct positive charges is bounded, without a common scale hypothesis. The odd-a binary threshold also applies to every height, but its row count is not bounded here. Neither is an absolute X or odd-a cap, or a closure/Lean proof of official H2.

## 1. Exact setting
The prior exact setting is n=2^a 5^e prod p, a odd, e=4 mod8, ordinary distinct primes outside 2,5. The original equality is
 (2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p.
Ordinary supply is unique, child labels decrease, trees are complete and disjoint. Each row p_v+1=2^h_v 5^w_v prod(child p), h>=1,w>=0. Define X as binary-side total five-charge, Y=floor(X log_2 5) as five-side total height. Then X>=1, Y log_5 2<X, Y<(7/3)X, five-source root product (5^e+1)/2 and total (H5,W5)=(Y,e-X). Binary-source root 3 is isolated; delete it. Nonbase binary root product (2^a+1)/3 and total (H2,W2)=(a-Y-2,X). Every tree's root r satisfies r*F=2^H 5^W, F=prod(1+1/p); products of F over any disjoint subcollection are <2. These are inherited exact identities from internal-mark-order-budget and odd-transfer-coloring. All nonbase binary roots have odd half-order >=3; five roots have positive half-order dividing e.

## 2. Prime-value polynomial theorem for ANY number of marks
Given a finite rooted tree, put P_v(T)=c_v T^d_v prod_child P_u(T)-1, with integer c_v>=2, d_v>=0. Let P be its root polynomial, D=sum_v d_v>0, C=prod_v c_v.
(i) P_v(1)>=1 for every vertex, degree P=D and 1<=lc(P)<=C. This follows recursively: when the local degree is positive, the leading coefficient multiplies the child leading coefficients (degree-zero children are positive constant values); when degree is zero, subtracting 1 gives a positive constant <= product of the coefficients.
(ii) For complex |z|>=1, recursively |P_v(z)|>=c_v |z|^d_v prod |P_child(z)|-1>=1. Thus every complex root of P is strictly inside the unit disk.
(iii) Every nonconstant P_v has a real root in (0,1). If it has a nonconstant child, inductively take that child's positive root: P_v takes value -1 there, and P_v(1)>=1. If all children are constant, nonconstancy means d_v>0, so P_v(0)=-1 and P_v(1)>=1. Use continuity.
(iv) If M>=2 is integer and P(M) prime, P is primitive and irreducible over Q. For any nonconstant integer factor A of P, every root alpha satisfies |alpha|<1, so |A(M)|=|lc(A)|prod|M-alpha|>(M-1)^deg(A)>=1. Any factorization into two nonconstant integer polynomials would give two integer factors of absolute value >1 of the prime. Content >1 is also impossible since the nonconstant primitive part evaluated at M has absolute value >1. Gauss' lemma gives the result.
This needs neither an upper bound on the degree nor an upper bound on coefficients. Do not identify lc(P) with full C when degree-zero subtrees exist; only lc(P)<=C is used.

## 3. Multi-mark resultant inequality
In a complete actual tree let B=5 or 2, r its prime root, N=ord_r(B)/2 with r|B^N+1. Pick an arbitrary integer block size g>=1 and arbitrary nonnegative integers d_v. In base five set w_v=g d_v+rho_v, rho_v>=0, c_v=2^h_v 5^rho_v. In base two set h_v=g d_v+rho_v, rho_v>=1, c_v=2^rho_v 5^w_v. The reserve of one dyadic unit in the latter is intentional to ensure c_v>=2. This places no restriction on which/how many vertices are marked, including ancestors and descendants simultaneously; an unmarked row has d_v=0.
Assume D>0; U=gD. Then r=P(B^g)=C B^U/F, hence r>B^U (C>=2,F<2), and U<=N because r<=B^N+1<B^(N+1). Write N=qg+t, 0<=t<g, q>=1. Use Q(T)=B^t T^q+1 if t<=g/2; otherwise Q(T)=T^(q+1)+B^(g-t). In both cases r|Q(B^g). In second case multiply B^N+1 by B^(g-t).
Let m be deg Q, s the smaller remainder t or g-t. Then s<=g/2 and m-1<=N/g. The integer resultant R=Res(P,Q) is divisible by r: reducing modulo r, the polynomials have the common root B^g in F_r, or equivalently evaluate the resultant Bezout identity at B^g. R!=0: otherwise P divides Q over Q by irreducibility, impossible since P has a positive real root and Q is strictly positive on positive reals. This nonzero argument works also for binary Q with nonunit leading coefficient, and for any degree D.
Writing alpha_i for the roots of P over C with multiplicity, the resultant product formula gives
 |R|=lc(P)^m prod |Q(alpha_i)| <= C^m (1+B^s)^D <= C^m 2^D B^(sD).
Compare r=C B^(gD)/F<=|R|. With c=log_B 2, L=log_B C:
 D(g-s-c) <=(m-1)L+log_B F,
 D(g/2-c) <=(N/g)L+log_B F.
Multiplication by 2g/N yields the order-weighted multivertex bound
 (g-2c) U/N <= 2L + 2(g/N) log_B F <= 2L+2 log_B F.       (A)
No counting of selected rows on the RHS: only the coefficient mass C, and F. Every selected own block charge is removed from C even for nested marks.

## 4. Disjoint global budgets on arbitrary common blocks
Select any disjoint true-root trees in each color, independently choose g_i and all d_v in each as above; any number of marks in each tree. Let U_i=g_i D_i>0 be total selected charge in that tree, N_i its half-order; residuals include everything outside selected blocks (including all unselected trees):
 E=e-X-sum_i U_i in five, J=a-Y-2-sum_i U_i in binary.
In five sum log_5 C_i <= Y log_5 2+E; in binary sum log_2 C_i <= J+X log_2 5. The selected F_i have product <2. Consequently (A) gives
 sum_i (g_i-2log_5 2) U_i/N_i < 2(X+E+log_5 2),      (B5)
 sum_i (g_i-2) U_i/N_i < 2(J+X log_2 5+1).            (B2)
Every left term in B5 is nonnegative because g_i>=1 and log_5 2<1/2; in B2 take g_i>=2 for nonnegative terms (inequality itself holds even at g_i=1). These are new order-weighted budgets for arbitrary depth, branching and count; unlike previous internal-mark square budget each tree may contain many selected rows.

In particular if all selected trees use a common g and at least one block is selected,
 five: (g-2log_5 2)(e-X-E)<2e(X+E+log_5 2),
 binary (g>=2): (g-2)(a-Y-2-J)<2a(J+X log_2 5+1).
For binary g=2 the inequality is trivial, and for no selections the original global inequalities hold with zero sum, without deriving a bound on g. The inequalities use N_i<=e or a.
Since U=sum U_i>=g, write S=X+E or S=Y+2+J respectively. If g>=S then U/(U+S)>=1/2. In five this gives g<4S+6log_5 2<4S+3, and in binary J+X log_2 5+1<S (because X log_2 5<Y+1), so g<4S+2. If g<S the same bounds are immediate. Thus a large common block with small residual is impossible even if arbitrarily many rows in arbitrarily many trees use it; no bound on summed degree or synchronization of shapes is required. This is a common-scale obstruction, not a proof that all forests have such scales.

## 5. Source-wide threshold cut, without any common scale assumption
For either source (delete 3 on binary), denote beta=5, k=2, exponent Z=e, own row exponent u_v=w_v; or beta=2, k=3, Z=a, u_v=h_v. The exact source root product R=(beta^Z+1)/k. For every positive integer g with at least one row u_v>=g, g<=Z. Replace a vertex's label by -1 if u_v>=g and stop following its children; otherwise compute its new integer label recursively by 2^h_v 5^w_v prod(new child labels)-1. Let C_g be product of these new root labels. By induction original labels and new labels agree mod beta^g. Since beta^Z+1=kR, beta^g | k C_g-1, which is nonzero (k=2 or 3, C_g integer).
Let A_g consist of vertices with u_v<g reachable from roots along paths all with u<g. Include no descendants below the first marked vertex. Define H_g=sum_A h, W_g=sum_A w. All new labels have nonzero absolute value >=1: at a cut it is 1, elsewhere the multiplier >=2 times nonzero integer product, then subtract 1. For uncut rows
 |new label| <= (2^h 5^w+1)prod|new child| <=3^h 5^w prod|new child|,
since 2^h+1<=3^h (h>=1). Thus |C_g|<=3^H_g 5^W_g. No descendant or marked charge is counted, including nested marks.
Five: 5^g<=|2C_g-1|<=3^(H_g+1)5^W_g; equality cannot hold between powers of 5 and this integer with positive 3-valuation. Therefore
 g < (H_g+1) log_5 3+W_g <= (Y+1)log_5 3 + sum_(w_v<g)w_v.     (C5)
Binary: 2^g<=|3C_g-1|<=4*3^H_g 5^W_g, so
 g <= 2+H_g log_2 3+W_g log_2 5
   <= 2+X log_2 5+log_2 3 sum_(h_v<g)h_v.                       (C2)
These work for arbitrary exponents and no scale synchronization. They use the source-product protection k, not primality of arithmetic replacements. The retained top-boundary version may be stronger than the sum over all smaller rows.

## 6. Effective elementary cap on e in X alone
Let 0<b_1<...<b_l be all distinct positive values of w_v in five forest, and m_j their positive multiplicities. Let m=sum m_j<=Y. Define L=floor((Y+1)log_5 3) (can compute exactly as largest L with 5^L<=3^(Y+1)); no equality in that logarithm. Let S_j=sum_(i<=j) m_i b_i, S_0=0.
Apply C5 at g=b_j:
 b_j <= L + S_(j-1).
Thus S_j+L <= (1+m_j)(S_(j-1)+L). Multiplication gives
 e=X+S_l <= X+L[prod_(j=1..l)(1+m_j)-1] <= X+L(2^m-1) <= X+L(2^Y-1).    (D)
If m=0 then e=X and the empty product convention agrees. Since Y<7X/3 and log_5 3<1, even the rough explicit integer-only bound
 e <= X+(3X+1)(2^(3X)-1)
holds for every actual solution, without transcendence or a shape hypothesis. This is a bound in terms of X, not the requested absolute X bound. It is a simpler direct elementary estimate, independent of earlier effective-peeling/Matveev bounds for bounded critical counts; no historical novelty claim.
If l>=1, AM-GM gives prod(1+m_j)<=(1+m/l)^l, so
 e <= X+L[(1+Y/l)^l-1].
In particular if l=1, e<=X+LY, even if all charged vertices occur in the same tree and form a nested chain. For l<=L0 fixed, use prod(1+m_j)<=(1+Y)^L0 to obtain e=O_L0(X^(L0+1)). More sharply, m<=Y and e/X^2 growing force multiplicity/number-of-distinct-charge complexity by D; no claim l must be unbounded for superquadratic growth (l=2 can permit cubic growth).
On binary side similarly let b_j distinct positive h and m_j multiplicities, S_j their cumulative height. With A=2+X log_2 5, lambda=log_2 3, C2 gives b_j<=A+lambda S_(j-1), so
 a=Y+2+S_l <=Y+2+(A/lambda)[prod(1+lambda m_j)-1].
Binary m is not bounded by X; in particular pure unary rows of height 1 can be arbitrarily numerous at present. No use of this formula to infer an unconditional bound on a or X.

## 7. Status and sources
- Direct predecessor: https://github.com/miracleyacchi-lab/open-math-research/blob/4bea9eb350e30cfce85cabfa0c6781be76873c9d/Erdos1052/Reports/internal-mark-order-budget-20261215/PROOF.md (one arbitrary row per tree).
- Exact odd-a setup: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215 .
- Prior distinct direction: https://github.com/miracleyacchi-lab/open-math-research/tree/ba7001119fe5afdfa2ae5c4b0961832fe63aa603/Erdos1052/Reports/congruence-frontier-bound-20261215 (root-connected cut by label residue 1 mod source order, not own exponent threshold).
- Prior Matveev-based compressed critical cap: local effective_critical/PROOF.md, source links in earlier ledger. Here proof is elementary; resultant properties are standard determinant/product identities, and all substantive arithmetic inequalities are derived above.
- Official assigned problem: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 .
No absolute bound on X, no unconditional absolute odd-a bound, no actual H2 witness, no Lean check/submission. Remaining: jointly control transfer X and binary height, rather than replace X by a constant in D. The finite checks are arithmetic regression controls, not a proof by finite search.

## 8. Exact replay
Two byte-identical checker runs: 449 locally admissible complete prime trees; 211 binary and 321 five polynomial profiles (90 and 84 respectively with multiple marks), 49 binary and 54 five exact resultants (19 and 8 respectively with multiple marks; both remainder directions represented). 9,876 binary and 3,689 five disjoint source-blind threshold cuts, 7,122 and 2,216 respectively with multiple frontier vertices. Three clean full individual source controls (one nontrivial five threshold); seven additional threshold checks allowing nonclean individual sources, including six binary. 3,000 independent grouped recurrence arithmetic checks. Source-blind controls do not satisfy full source equalities; full individual source controls are not claimed to be global UPN solutions. No target counterexample/witness generated. SHA256SUMS binds the report, checker and both logs.
