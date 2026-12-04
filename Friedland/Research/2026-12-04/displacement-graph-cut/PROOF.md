# Universal graph/cut rank lemma, displacement obstruction, and polynomial selected-block ranks

2026-12-04 JST. Target `Arxiv.0805.3777.isGenericRank_of_le_critical`.
Starting shared ledger blob `f6eb06ef70667c90b646588bb80cbcbe00b5f186`, source file blob `10df24fcdb1eb7ac3d97c3a6226adbfb7c696128` (recorded source `de4c0efe6f5b15b0994c9d4acdd21c450c700c8e`). Read VERIFICATION.md, RESEARCH_WORKFLOW.md, hybrid-augmented-cross-gale/PROOF.md (8d06d15df1380f66be8a7cf84fefbf9117368dc8), first-order-block-rank/PROOF.md (69984a0fa8f4c8fdc54a4753bf49e2bfce15422b), and the earlier multiple-cut/indicator constructions. This research corrects the target for the enlarged auxiliary model; it does NOT prove the complete Friedland conjecture. The geometric application depends on the prior multiple-cut realization (ce60231807e53e197fd3cd7c1a4c71a4fe1a6fe1). No literature priority claim and no new Lean kernel acceptance.

## 1. Model and notation

Let 1<=n<=b, 2<=f<=b, k>=1. Work over C, with distinct nonzero v_i and arbitrary w_i for i=1,...,b. The first n nodes are selected. Let F be an f-plane of C^b containing the all-ones vector; H=f-1. Let K_ij=(w_j-w_i)/(v_i-v_j) for i!=j, K_ii=0. Let G be k by n. The base enlarged map Phi_0 acts on R_i in F, R_i(i)=0, and outputs

    (sum_i G_li R_i, sum_i G_li (K_i hadamard R_i)) for l=1,...,k.

Its domain dimension is nH on the full-rank chart. Denote its generic rank by rho_0(n,k;b,f). The unrestricted parameters here are those of this particular enlarged model, not arbitrary actual normals. For the geometric application take 4<=a<=b, 2<=h<=b-2, S=a+b-2, d=S+h, r=ab-d, 1<=u<=min(a-3,b-h-1), H=h+u, f=H+1, A=a-3-u. Then d=b+f+A. By the previous actual multi-cut construction, b distinguished normals are obtained by arbitrary independent h-plane cuts of the H-planes T_i=(R_i,K_i R_i,L_i R_i), with independently choosable A graph functionals per selected label. In the actual realization the coordinate-linear F is represented by a matrix with first column ones, and simple-spectrum opens yield the background rank-one pairs. Nonzero minors on selected normal charts persist in all r actual pair parameters. We use this proved construction, not a supposition of generic independent normal subspaces.

## 2. A universal rank obstruction: the naive maximal-rank target is false

Write D_v,D_w for diagonal matrices on the source or target coordinates as indicated by their size. The exact identity (v_i-v_j)K_ij=w_j-w_i holds off diagonal. Put

    U_3=ker [G; G D_v(source); G D_w(source)],
    P=F intersect D_v(target)^(-1) F.

For L in U_3 tensor P, define M=D_v(source)L-L D_v(target). Each row M_i lies in F and its selected diagonal coordinate vanishes. Also GM=0. By the divided-difference identity,

    K hadamard M=L D_w(target)-D_w(source)L,

including the zero diagonal. Hence G(K hadamard M)=0. The map L->M is injective on U_3 tensor P whenever all G columns are nonzero: if M=0, L is supported on the n selected diagonal cells; GL=0 forces each of these cells zero. Therefore, for all such factors,

    dim ker Phi_0 >= [n-3k]_+ [2f-b]_+.                         (1)

The two factor dimensions on the right are the generic exact dimensions of U_3 and P. For U_3 take G columns one-hot, at most three per row until rank min(n,3k), with independent triples (1,v_i,w_i); the corresponding nonzero minor gives the generic rank. For P, the sum F+D_v F has generic dimension min(2f,b). Witness F spanned by indicators of f groups: if 2f<=b use all groups of size>=2, otherwise use sizes 1 and 2; each group contributes min(2,its size) independent directions. This F contains ones, so both dimension equalities are nonempty open conditions in the required parameter space. The injection is not based on numerical ranks.

In particular take any integer m>=1, n=b=6m+1, k=2m, f=3m+1. Then nH=18m^2+3m<=k(b+f)=18m^2+4m, but (1) forces a nonzero kernel. This is an infinite counterexample to the naive enlarged-model claim rho_0=min(nH,k(b+f)), NOT a counterexample to the original tensor conjecture. It can be put in the prior a>=4 actual flexible-model parameters by taking any allowed u and h=H-u (with h>=2 and f<=b), for example a=5,u=2 and m>=2, A=0.

### When this particular obstruction is stronger than dimension counting

Suppose s=n-3k>0,t=2f-b>0, D=n(f-1)-k(b+f). Then

    2(D-st)=s*b+(2*k-s)*t-2*n.

If s>=2 and s<=2k this is nonnegative since b>=n. If s>2k, use t<=b to bound it below by 2kb-2n>=0. Thus the obstruction strictly exceeds max(0,D) only if s=1 and b+(2k-1)t<6k+2. For k>=3,t>=2 the latter is impossible by b>=3k+1; for k=2,t=2, b is even>=8, also impossible, and t>=3 is impossible. For k>=2,t=1, it is exactly b odd, 3k+1<=b<=4k+1, f=(b+1)/2. Here D=(b-4k-1)/2<=0 and the forced extra defect is 1. For k=1,n=4 the only possibilities are (b,f)=(4,3),(5,3), also forcing one extra rank defect relative to dimension counting. This is the exact characterization of strictness of bound (1), not a classification of all possible defects of Phi_0.

## 3. Exact general graph-augmentation and independent-cut rule

The following argument works for any irreducible parameter family of maps from a direct sum of n equal H-dimensional labelled spaces to a base target, which is invariant under permutations of its n labels. The extra graph outputs have the form sum_i G_li phi_(i,j)(x_i), with k coefficient rows, A extra coordinate indices j, arbitrary independent linear forms phi_(i,j) on the source spaces, and generic full-spark G (every <=k columns independent for k<=n). The same label permutation acts on G. If k>n, use independent columns; in this model the base is already injective. Assume k<=n. For the Gale model in section 1 all the hypotheses are satisfied on the full-rank basis charts; permute the selected coordinate rows and their labels simultaneously.

Let K0 be the generic base kernel, D=dim K0. In K0* let P_i be the image of the source-coordinate dual by restriction. Their sum is K0* because the original domain is a direct sum. On a common generic parameter point, for each subset I the dimension of sum_(i in I)P_i attains its maximum, by nonzero minor products on the irreducible constant-kernel-dimension chart. Permutation symmetry makes these maxima a function sigma(z) of z=|I|, and submodularity gives discrete concavity. In particular sigma(0)=0,sigma(n)=D. Its nonincreasing integer increments imply

    sigma(z)>=q*z+min(z,r0), D=nq+r0, 0<=r0<n.                (2)

For a proof of (2), if the z-th increment is >=q+1 then the first z increments already total at least z(q+1); otherwise the remaining increments are <=q, so their total is at most (n-z)q and the prefix is at least zq+r0. This proves the bound in both cases.

Put m=min(D,kA). Choose balanced integers m_i summing to m, with m_i=floor(m/n) or ceil(m/n). They satisfy 0<=m_i<=A. For any subset I of size z, sum m_i over I is <= the balanced-prefix expression for m, which is nondecreasing in m and thus <= the right side of (2). By linear Hall--Rado, select m independent representatives in K0*, taking m_i from P_i. To recall the proof of this lemma: if a nonempty proper sublist of spaces is tight, solve it by induction, quotient by its sum and use the inequalities on the remaining spaces; if no proper sublist is tight, choose a nonzero representative for the last space and quotient by its line, preserving the other strict inequalities. This works with repeated spaces, hence with m_i copies. Lift each chosen representative to a source linear functional.

Allocate the m_i forms of each label to distinct extra rows, choosing the m_i least-loaded of A rows at that step. Loads remain within one of each other, so the final maximum load is ceil(m/A)<=k. (A=0 is immediate.) At each extra row the used labels are distinct, and their G columns are independent. Hence that row's k outputs recover all its assigned forms on K0. The entire extra map restricted to K0 has rank m. All forms are freely choosable by hypothesis. The dimension bound gives the opposite inequality, so the generic rank is EXACTLY

    rho_expanded=min(nH,rho_0+kA).                           (3)

The construction is at a generic base point, not at an arbitrary special base point with coincident projections. A nonzero extra minor proves the generic statement; no false genericity claim about fixed arbitrary kernels is needed.

For the independent h-plane cut, let rho(z) be the generic rank of the sums of the augmented source images for z labels. Simultaneous maxima, label symmetry and submodularity give rho(z)>=z*rho(n)/n. Put M=min(nh,rho(n)), e=nh-M. Adjoin a common auxiliary e-dimensional space to every source image and take h copies of each. For every subset I, rho(|I|)+e>=h|I|, so Hall--Rado gives nh independent representatives. Project away the auxiliary space: their span has dimension >=M. Within each label extend the projected representatives to an h-plane of its H-plane if needed. Since G_i!=0, these are genuine choices of h-dimensional source subspaces. Thus maximum rank after independent cuts is min(nh,rho(n)), and by (3) exactly

    rho_cut=min(nh,rho_0+kA).                                (4)

In the multiple-cut geometric realization this is the exact optimum in the flexible family and a lower bound for generic rank of actual normals. The simple-spectrum conditions in the actual realization are nonempty opens and intersect the nonzero graph/cut witness minors in the common affine parameters; consequently (4) applies to every allowed u, n<=b. The formula also covers rank-deficient/superabundant budgets; it is not merely a sufficient injectivity condition. It does not identify the unrestricted base rank rho_0 or the rank of actual normals outside that family.

## 4. Exact dual reformulation without divided differences

The full base kernel can be represented without any fractions. For an n by b matrix L require

    (G D_v(source)-v_j G) L_:j=0,
    (G D_w(source)-w_j G) L_:j=0    for every j,
    every row of D_v(source)L-L D_v(target) lies in F.       (5)

The map from this linear solution space to ker Phi_0 given by L->M=D_v L-L D_v is surjective: divide M_ij by v_i-v_j off diagonal and choose any diagonal values of L. The divided-difference identity gives (5), since the diagonal factors in these column equations vanish. The kernel of L->M is exactly the n-dimensional diagonal space, automatically satisfying (5). Thus (5) modulo this diagonal space is precisely the original base kernel, not just an upper bound. For a selected target j<=n the stacked two column constraints have generic rank min(n-1,2k) (its j-th column is zero); for an unselected target rank min(n,2k). Witness by assigning the nonzero columns to coordinate rows of G at most two per row, with independent pairs of difference vectors (v_i-v_j,w_i-w_j). A finite product gives the ranks simultaneously. If n<=2k, (5) has only diagonal solutions before imposing the F constraint, so rho_0=nH for every F with the required source-plane dimensions at generic nodes/G.

If n>2k, quotienting each selected column by its diagonal gives total dimension b(n-2k)-n before the row-membership conditions. All M columns are in ker G, dim n-k. The F conditions are thus a linear map to (ker G) tensor (C^b/F), dimension (n-k)(b-f). The dimension-count lower bound on its kernel is nH-k(b+f), and the unavoidable kernel in section 2 is an explicit subspace of it. This is a universal reduced formulation; it does not assert the remaining map has maximal rank.

## 5. Polynomial witnesses: selected-bearing target blocks, arbitrary ratios n>=3k

Let a target block have m>=f0>=2 coordinates and f0-dimensional F0, with z of the n source labels among its coordinates. Use polynomial evaluation F0=P_{H0+1} (degree <H0+1) at its m distinct target nodes, where H0=f0-1. Every source polynomial R_i uniquely decomposes as (v-v_i)p_i(v)+c_i, deg p_i<H0. For the z selected labels in the block c_i=0; for the other n-z sources c_i is unrestricted. At target j the contribution of p_i to Q is (w_i-w_j)p_i(v_j). Define for each coefficient row l

    P_l=sum_i G_li p_i, B_l=sum_i G_li v_i p_i, C_l=sum_i G_li w_i p_i.

The p-part of the output in that row is (v P_l-B_l, C_l-W P_l), where W is diagonal multiplication by target w values. The triple-moment coefficient matrix [G;GD_v;GD_w] has generic rank min(n,3k) by section 2. The row-output map on triples in P_{H0}^3 has kernel parametrized by P in P_{H0-1} with W P in P_{H0}; B=vP and C=WP. Since evaluation at the m>=H0+1 nodes is injective on P_{H0+1}, the row kernel has dimension

    ell=[2H0-1-m]_+.

Indeed the sum of the two subspaces P_{H0}+W P_{H0-1} has generic dimension min(m,2H0-1). To witness maximal rank, choose W supported on H0-1 coordinate positions, nonzero there; the second subspace spans those positions, and the restriction of P_{H0} to the complement has rank min(H0,m-H0+1) by Vandermonde interpolation. This is a nonempty open for w. Together with the triple-moment rank open, it proves the general p-part lower bound

    rank >= H0*min(n,3k)-k*ell.                              (6)

It is exact when n>=3k (all moment triples possible), or ell=0 (row map injective). For n<=2k with no outside constants, section 4 gives exact injection directly.

Now assume n>=3k. The p-part has rank k*min(3H0,m+f0). Its first output P_{H0+1} is onto. At fixed first output, the available Q differences are P_{H0}+W P_{H0-1}; thus the remaining quotient has dimension B0=[m-2H0+1]_+ per row. An outside constant c_i contributes the vector (1,K_i), and its first output can be removed by choosing P=0,B=-1,C=0 in the p-part. Its remaining contribution is G_i tensor the class of K_i in C^m/(P_{H0}+W P_{H0-1}). If B0>0, any <=B0 such outside-source classes are generically independent. Proof: specialize W supported on H0-1 positions as above. On the remaining m-H0+1 distinct target nodes, scale outside w_i to infinity; their scaled divided differences tend to nonzero multiples of 1/(v_i-v_j), with no poles since the sources in question are outside the block. These vectors are independent modulo P_{H0} for a list of q<=B0: a polynomial of degree <H0 plus a combination of q simple fractions vanishing on all m-H0+1 targets, after multiplication by the distinct source pole factors, has numerator degree <=H0-1+q<m-H0+1. It must vanish identically, and the residues give zero coefficients. This proves the required projected minor is not identically zero. Assign the G columns of each selected subset of outside constants to k coordinate rows, at most B0 per row, to get the rank min(n-z,kB0) of the sum of these class vectors. Their witness minors, the quotient-rank condition and the triple-moment rank condition all hold simultaneously by the nonzero-minor product in the SAME parameters. If B0=0 there is no further rank to add.

Hence the exact maximum for this polynomial selected-bearing block, for EVERY n>=3k, m>=f0>=2, 0<=z<=min(m,n), is

    k*min(3(f0-1),m+f0)+min(n-z,k*[m-2f0+3]_+).            (7)

For f0=1 there is just the outside-constant system with generic rank min(n-z,k(m+1)) by augmented Cauchy minors (or the preceding augmented-cross theorem). A completely unselected block can alternatively use the exact augmented-cross theorem min(n f0,k(m+f0)) of hybrid-augmented-cross-gale section 1 for arbitrary n,k. This is a constructive new selected-bearing block formula, not an unrestricted optimality claim for all F0 or for n<3k.

Using a direct sum F=direct_sum F_j over any partition of b target coordinates (with total f basis directions) gives independent target blocks in the enlarged map. For each source its diagonal condition is only in its own target block; outside constants are genuinely free. All rank witnesses have nonempty minor opens in the same node and coefficient parameters, so they can coexist. The block ranks add. Then (3)-(4) extend ANY such rank bound to the independently realizable graph rows and actual h-plane cuts. In particular the previous indicator/hybrid ranks can be combined with arbitrary free graph dimensions without a separate case-by-case graph construction.

## 6. Uniform dimension-limited injection in a band of arbitrary normal sizes

For all selected labels in a single polynomial block (m=b,f0=f,z=n), combine section 5 and section 4 to obtain the base lower bound

    P(b,f,n,k)= nH                           if n<=2k,
                H*min(n,3k)-k*[2H-1-b]_+     if n>2k.       (8)

Thus actual rank in the small-normal flexible range is at least min(nh,P+kA). In particular, whenever an allowed u satisfies

    2h-1-A <= b <= 2(h+u)-1, A=a-3-u,                       (9)

ALL n<=b and k with nh<=kd have actual Gale injection. Proof: if n<=2k use (8). If n>=3k the second inequality in (9) gives base rank k(b+f); (3)-(4) then attain min(nh,kd). If 2k<n<3k, put ell=2H-1-b; the first inequality gives ell<=2u+A, so nH-k ell+kA >= nh+(n-2k)u >= nh. These cover all n,k, not a fixed-size base. An equivalent convenient band allowing choice of u is

    max(2,ceil((b-2a+7)/2)) <= h <= min(b-2,floor((b+a-3)/2)).

To check existence of u: if b>=2h-1 choose u=max(1,ceil((b+1-2h)/2)); the lower h inequality gives u<=a-3, and h<=b-2 gives u<=b-h-1. Then (9) holds. If b<2h-1 choose u=1, A=a-4; the upper h inequality is exactly b>=2h-1-A. This new theorem imposes no remainder or parity constraint on the admitted batches. It is not all h or all n>b. It overlaps earlier sufficient methods: on the same previous 11135 endpoint formats, the implemented restricted-DP union did NOT increase the 7044 covered formats, nor the previously attained row-menu capacities. This numerical comparison is reported as a limitation, not hidden or counted as a gain.

## 7. Corrected universal target and implications

The proved upper bound for the base model is

    rho_0 <= min(k(b+f), n(f-1)-[n-3k]_+[2f-b]_+).          (10)

A natural corrected conjecture is equality in (10) for generic F, nodes and G. Exact tests for every b=3..16,f=2..b,n=1..b,k=1..n, at GF1009 and GF1013, matched (10) in all 18354 tested cases. This is a conjecture, NOT a characteristic-zero proof for arbitrary sizes. The finite tests certify only those individual generic lower bounds (nonzero minors lift to C); the universal upper bound is already proved. In particular a weaker sufficient remaining target is

    rho_0 >= min(n(f-1)-1,k(b+f))  for f>=4,n<=b.           (11)

The strict-obstruction classification of section 2 shows that (10) is consistent with (11); the exceptional cases with f=3 lie outside the small-normal enlarged f>=4 regime. If (11) were proved universally, then by (3)-(4), h=H-u and u>=1, nH-1>=nh, so all small-normal batches n<=b would have rank min(nh,kd), without ANY remainder, parity or normal-size band condition. This is a precisely formulated general goal rather than a collection of fixed complement dimensions. Equations (5) give an alternative denominator-free route: quotient out the explicit displacement kernel from section 2 and control the remaining row-membership map. No implication from finite evidence to a general proof is made.

Even (11) would not by itself close Friedland: arbitrary h>=b-1, actual batches n>b and all-r grouping/overlap budgets still remain. For the full actual Gale equivalence, for K=r-c choose G of full row rank K and Z of rank c with kernel equal to its row space. The dual tangent tensor factors through Z with values in N_i iff all Gale sums vanish. Full column rank of the actual Gale map gives original full derivative; dominance of the polynomial sum map over C and parameter-count lower bound then give the expected generic rank. Independent proved batches can coexist by nonzero minors on the common actual pair factors, but their integer budgets must fit K. The general theorem does not claim all such budgets fit.

## 8. Verification status and references

See AUDIT.md and actual executable scripts/logs. All proofs above are algebraic; the prior actual multiple-cut theorem is a stated paper-level dependency. Local lean/lake not available. No new kernel validation or official submission. Friedland's conjecture remains open in this research. Sources: https://arxiv.org/abs/0805.3777 ; https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; prior shared-ledger multiple-cut, optimized-indicator, hybrid-augmented-cross proofs. The divided-difference displacement identity used here follows directly from the definition (no external rank theorem assumed).
