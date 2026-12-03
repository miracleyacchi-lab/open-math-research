# Uniform rectangular Segre-normal batches by duality and independently chosen hyperplanes

2026-12-03. Target: `Arxiv.0805.3777.isGenericRank_of_le_critical`. Start ledger blob `691122072f991844dbe53b6961176994d8d22dda`, source `de4c0efe6f5b15b0994c9d4acdd21c450c700c8e`. Read `VERIFICATION.md`, `RESEARCH_WORKFLOW.md`, previous `universal-square-batches/PROOF.md`. This note proves the rectangular batch theorem over C for every parameter in its stated domain; it is not the full Friedland conjecture. The main proof below is independent of the prior near-central square repair and finite square seeds. Only the subsequent application to external columns uses the earlier two-arm theorem F061; the subsequent restriction lift is conditional on the earlier RestrictionCarry theorem. No literature priority claim, no new Lean-verified geometry or official acceptance.

## 1. The precise theorem

Let A,Z have dimensions a,t over C. Assume a>=4, t>=2, 0<=h<=t-1 and put p=(a-1)(t-1)+1-h. Let (x_i,z_i), i=1,...,p, be generic marked pairs in A x Z; p>=t. Write V for the annihilator in A* tensor Z* of all x_i tensor z_i. Write N_i for the subspace of V that also annihilates x_i tensor Z and A tensor z_i. Generically dim N_i=h (the p-1 other pair evaluations in the (a-1)(t-1)-dimensional tangent quotient are independent, witnessed by coordinate products). For generic X* in A, every N_i evaluates injectively at X* in the range h<=t-1. For EVERY subset I of n<=t labels and EVERY q>=0, there exist coefficient rows Y in C^(q x n) such that the actual common-X* evaluation map

    direct_sum_(i in I) N_i -> (Z*)^q,
    (H_i) -> (sum_i Y_(l,i) H_i(X*,-))_(l=1,...,q)

has rank min(n h, t q). In fact the rank condition is generic in the factors and coefficient rows; the finitely many subset conditions can be imposed simultaneously. This is for arbitrary t,h,n,q, not merely square batches. The rank upper bound is the ordinary source/target dimension bound. The boundary h=t-1 is proved directly below, and h=0 or q=0 is vacuous.

## 2. A full-rank theorem for the cross Cauchy block (all ratios)

Use two disjoint node sets: n target nodes (s_i,f_i) and m source nodes (s'_j,f'_j), all scalar s values distinct and all scalar f values distinct. Set K_ij=(f'_j-f_i)/(s_i-s'_j), so K has no zero entries. For V of size n x g and Y of size q x m define

    M_(i,l),(j,k) = K_ij V_(i,k) Y_(l,j).

For 1<=g<=n and 1<=q<=m, the maximum (generic) rank of M is min(n q,m g), for all positive n,m. No assumption that K is an arbitrary matrix. We also use the boundary cases m<=q,n>=g or m>=q,n<=g, allowing the indicated inequalities to be strict in the opposite direction. In the first case take the m columns of Y independent and V of column rank g; the source coefficients can be recovered individually at every target, proving injection. In the second case take V of row rank n and Y of row rank q; each source's evaluated coordinates can be chosen independently, proving surjection. These are the required smaller boundary witnesses. If q=0 or g=0 the rank formula is immediate.

**Duality.** Suppose 0<g<n, 0<q<m. Regard the evaluated variables as a matrix H in C^(n x m), its columns in U=col(V), dim U=g. The equations are (K hadamard H)Y^T=0. Put A0=U tensor C^m, B0=C^n tensor ker Y. If delta=dim(A0 intersect K^(-1)B0), the rank is m g-delta. All bilinear perpendiculars here use the ordinary nondegenerate coordinate pairing (no complex conjugation). The perpendicular of A0+K^(-1)B0 is A0^perp intersect K B0^perp. This is the kernel of the reciprocal-K map with V' a basis of U^perp and Y' a row basis of ker Y, parameters g'=n-g, q'=m-q. Its dimension is n q-m g+delta. Thus maximal rank is equivalent for the two maps, including when their shapes are not square. Swapping all s and f values realizes reciprocal K in the same divided-difference model.

**Induction.** Induct lexicographically on (n+m,g+q) in the domain n>=g,m>=q. For n=g or m=q use the boundary witnesses. If n>g,m>q and n<2g,m<2q, dualize to strictly smaller g+q. Otherwise split one cluster into g targets and q sources, and the other into n-g targets and m-q sources, leaving g,q unchanged. The first cluster is square and full. If the second is still inside the main domain, use smaller n+m; otherwise at least one of n-g>=g or m-q>=q holds, so the applicable boundary case is full. The two rank counts sum to min(n q,m g), since the first cluster is square. For a literal coupling, in cluster j set s=S_j+epsilon*s_local with distinct centers S_j, and f=F+epsilon*f_local, after shifting local f values to avoid coincidences across clusters. Internal K remain fixed, cross K=O(epsilon). Concatenate V rows and Y columns. At epsilon=0 the rank minor from the separate full blocks is nonzero; it is therefore a nonzero rational function and some nonzero epsilon works. All distinctness conditions can hold simultaneously. This proves the theorem by a terminating induction.

We can require the first column of V to be the constant vector 1 whenever g<=n. Indeed choose a generic witness (rank is a nonempty open condition) with no zero row of V. Some vector in col(V) has full support because a finite union of proper subspaces cannot cover a vector space over C. Rescale rows by its inverse coordinates (preserving rank), and change basis so it is the first column. Similarly, when q<m we can require Y 1=0: choose generic Y for which deleting any column retains rank q, hence ker Y has a full-support vector, and rescale its columns. These normalizations preserve the cross rank. Consequently the same rank is a nonempty open condition with these normalizations imposed, and can be combined with other nonempty opens in the shared normalized variables.

## 3. Cauchy square model with at most one rank defect, proved for every t,h

For t node pairs (s_i,f_i), use K_ij=(f_j-f_i)/(s_i-s_j)=K_ji off the diagonal and K_ii=0. Let U_i be t affinely spanning points in C^h and let Y_i be columns of an h x t coefficient matrix. An affine form ell_i with ell_i(U_i)=0 has h variables, and the square evaluation is

    output at j = sum_i Y_i K_ij ell_i(U_j).

For every 0<=h<t the rank is at least th-1 (and it is full for every even t). This bound, not the false assertion that the odd Cauchy model always has full rank, is enough for the rectangular theorem.

**Duality with exact kernel dimension.** The symmetry h -> t-1-h follows from the following literal calculation. We may choose Y generically with rank h and every deletion of a column still of rank h; these are nonempty opens compatible with any witnessed rank lower bound. Rescale columns so Y 1=0, preserving rank. Take (1,U') a basis of ker Y, and let Y' be a row basis annihilating (1,U). Put h'=t-1-h. The original kernel evaluated entries H_ij=K_ij ell_i(U_j) have columns in ker Y and diagonal zero, so uniquely H_ij=(U'_i-U'_j) dot W_j, with W_j in C^h'. A row divided by off-diagonal K (and with zero at i) belongs to span(1,U) precisely when annihilated by Y'. This gives, for each i,

    sum_j Y'_j (1/K_ij) (U'_i-U'_j) dot W_j = 0,

which is the dual square model with reciprocal K (node swap) and affine points U'. This is a linear isomorphism of kernels. It also works with h'=0, using the empty variables convention. The boundary h=0 is empty and h=t-1 full: use a simplex U and Y with every t-1 columns independent; at each target the other t-1 source values are independent variables. The cluster addition from section 2 works for square Cauchy models with the same h and widths t1,t2>=h+1, adding their attained ranks (within each cluster the affine points span, and cross K tends to zero).

**Even widths.** Strong induction on width; reduce h by duality to h< t/2. If h is odd, split t into even widths h+1 and t-h-1, both at least h+1. If h is even and t=2h+2, use two simplex blocks of width h+1. If h even and t>=2h+4, use even widths h+2 and t-h-2. In all cases the widths are smaller, and either even or simplex. This proves full rank for every even t and every h. The boundary h=0 is excluded from the splitting step.

**Odd central width t=2h+1, h>=1.** We give a single uniform construction. Choose h+1 affinely independent simplex vertices U_0,...,U_h in cluster I and h vertices J_l, l=1,...,h, in cluster J. Let lambda be the affine form with lambda(U_i)=(-1)^i for i>=1 and lambda(U_0)=-lambda(U_h). Choose J_l as midpoint of (U_l,U_(l+1)) for l<h, and J_h midpoint of (U_h,U_0). All J_l lie in lambda=0 and are affinely independent (the h edge midpoints on a path through all h+1 simplex vertices are linearly independent in barycentric coordinates, by successive endpoint elimination). Let beta_i be the simplex barycentric functions. Set Y^I_0=ones, Y^I_l=e_l for l>=1 and Y^J_l=e_l. Choose internal I nodes with distinct s and f, all K^I nonzero (e.g. positive distinct s_i and f_i=s_i^2). Choose J internal nodes generically with K^J nonzero. At the uncoupled limit the I block is invertible (each target uses the basis Y^I_k, k!=i). The J block has rank h(h-1), because each form on J is determined up to a multiple of lambda and the independent Y^J label coordinates separate off-diagonal evaluations. Its right kernel is alpha_j*lambda, j=1,...,h, its left kernel the j-th output coordinate at target J_j.

Put the s nodes of I and J in clusters with centers 1 and 0, respectively, and f nodes at common center, as in section 2. Cross K/epsilon tends to f^J_l-f^I_i. The I inverse gives the leading Schur map of order epsilon^2 from the h right-kernel coefficients to the h left-kernel coordinates. To compute its entries, at I target i let c_(ki)(e_j) denote coefficient of Y^I_k in the basis of all Y^I_l except i. This is delta_(kj) when i=0, and for i>=1 it is delta_(ij) at k=0, delta_(kj)-delta_(ij) at k>=1,k!=i. The Schur matrix H (the overall minus sign has no rank effect) is

    H_(l,j) = sum_(i!=k in I) (f^J_l-f^I_k) (Y^I_k)_l
                   beta_i(J_l) lambda(U_i) c_(ki)(e_j) (f^J_j-f^I_i)/K^I_ki.

This follows by expanding the first cross output lambda(U_i) sum_j (f^J_j-f^I_i)e_j alpha_j in the indicated basis, dividing by K^I_ki to obtain the affine form's value at U_i, and evaluating that form at J_l in the return cross output. For l<h the only nonzero barycentric coordinates of J_l are l,l+1. Also (Y^I_k)_l vanishes unless k=0 or k=l. Thus row l has nonzero entries only at j=l,l+1, and

    H_(l,l+1) = beta_(l+1)(J_l) lambda(U_(l+1))
        (f^J_(l+1)-f^I_(l+1))
        [ (f^J_l-f^I_0)/K^I_(0,l+1) - (f^J_l-f^I_l)/K^I_(l,l+1) ].

It is generically nonzero: for f^I_i=s_i^2 the two denominators differ, so the bracket is a nonconstant affine function of f^J_l. For h=1 the required rank lower bound is zero. For all h the (h-1) x (h-1) minor in rows 1..h-1 and columns 2..h is triangular with these nonzero diagonal entries. The Schur map therefore has rank >=h-1. Eliminating the invertible I block and the already full-rank h(h-1) portion of J, the remaining Schur matrix has this leading term at order epsilon^2. (The second elimination changes it only at order epsilon^4 because J itself is fixed and the cross Schur correction is order epsilon^2.) Some nonzero epsilon yields total rank at least h(h+1)+h(h-1)+(h-1)=th-1. This does not claim that central Cauchy squares are invertible or that the actual a=3 problem is nondefective.

**Other odd widths.** By duality reduce h<=(t-1)/2. The central case has just been handled, h=0 is empty. For t>=2h+3 split off the simplex block h+1. If h is even the remaining width is even and full; if h is odd it is odd and smaller, at least h+2, and by induction has deficiency at most one. Cluster addition now gives deficiency at most one, proving the asserted bound uniformly, with no finite-base enumeration.

## 4. Exact rectangular dualization and a corank-one bound (all t,h,n,q)

Let 1<=n<=t selected nodes, 1<=q<h<t, q<n. For the rectangular Cauchy evaluation use the first n source labels of the square model, but q coefficient rows, retaining all t targets. Put k=t-h, g=n-q, e=t-n. Normalize Y (rank q) so Y 1=0 and write ker Y=span(1,V') with V' of n x (g-1). Write G for a row basis of the annihilator of (1,U), size (k-1) x t with G 1=0. Every kernel evaluated array H has columns in ker Y, zero entries H_ii for i<=n, and row divided by off-diagonal K in span(1,U) with its i-th entry zero. Eliminating the diagonal variables gives the following exact dual matrix D, source variables W_j:

- at selected j<=n, W_j in C^(g-1), and H_ij=(V'_i-V'_j) dot W_j;
- at extra j>n, W_j in C^g, and H_ij=(1,V'_i) dot W_j.

For each i<=n, row membership equations are sum_j G_j H_ij/K_ij=0, omitting j=i. Hence D has n(k-1) rows and tg-n columns, and the kernels of R (original evaluation) and D are isomorphic. In particular

    rank R = n h - (tg-n-rank D).

There are no omitted variables for the unselected targets: they contribute e*g independent variables, not e*(g-1).

If g>=k, choose G supported on selected labels, with k-1 rows from a square coefficient system on n labels at affine dimension g-1. The reciprocal-K square of section 3 has row deficiency <=1. Selecting rows in coefficient space gives rank >=n(k-1)-1 (and full if g>k: choose a projection avoiding the at-most-one-dimensional left kernel). The G rows can be normalized to sum zero and are independent, by genericity. Thus D has rank at least min(n(k-1),tg-n)-1.

If g<k, use disjoint row groups for G: first g-1 rows only on selected labels and the remaining k-g rows only on extras. Here k-g=e+q-h<e, so the extras row group can have full rank and row sums zero. The selected part is the reciprocal-K square on n nodes, affine dimension g-1, with rank >=n(g-1)-1 (empty if g=1). The extra block is exactly the cross map of section 2 with n targets, e sources, g affine coefficients and k-g coefficient rows, since n>=g and e>=k-g. Its rank is min(eg,n(k-g)). The normalized common (1,V') and reciprocal nodes can satisfy both nonempty rank-open conditions by multiplying their nonzero minors. The row groups are independent, so G has rank k-1 and annihilates 1; choose (1,U) a basis of its kernel. The ranks add. Thus again rank D>=min(n(k-1),tg-n)-1. If the smaller selected square is full, this proof gives exact maximal rank for the original rectangular Cauchy model.

It follows that EVERY rectangular Cauchy model has generic rank >=min(nh,tq)-1. Cases q>=n are exactly injective (independent Y columns); q>=h follow from restricting the t-label square with deficiency at most one to n labels and adding coefficient rows; h=0 or q=0 trivial. For h=t-1 one can also see exactness directly: the S_i are all coordinate hyperplanes missing i, so each of the n selected target coordinates sees n-1 sources and each remaining target sees n sources. With full-spark Y the rank is n min(q,n-1)+(t-n)min(q,n)=min(n(t-1),tq). We do NOT replace deficiency<=1 by a claim of full Cauchy rank.

## 5. Removing the final possible defect by an extra affine dimension

For 1<=h<=t-2 define enlarged Cauchy evaluation subspaces T_i of dimension h+1 (affine dimension h+1, same kind of K), with coefficient rows Y. For generic K,U^+,Y and every subset I of n<=t labels,

    dim sum_(i in I) Y_i tensor T_i >= min(tq,h*n).                 (A)

If hn<tq, the corank-one bound of section 4 at h+1 implies (A), since n>=1 and both (h+1)n and tq are at least hn+1. If hn>=tq and q>0, start at affine dimension h with a Cauchy rank witness of deficiency at most one. Now q<n (h<t) and q<=h. In the dual calculation D has tg-n columns and n(k-1) rows, with column count >=row count because tg-n-n(k-1)=hn-tq>=0. Its left kernel has dimension at most one. Remove one coefficient-row direction from G, i.e. replace G by P G for a generic (k-2) x (k-1) full row-rank P. The induced dual map D' is the composition of D with P tensor identity. It has full row rank: the at-most-one-dimensional left kernel of D can be avoided by the image of P^T tensor identity (choose a coefficient direction of a nonzero left-null tensor and a hyperplane not containing it). If k=2 the target is empty. The smaller G still annihilates 1 and has independent rows, so corresponds to an enlarged affine space of dimension h+1. The same exact kernel calculation yields full row rank tq of the enlarged original evaluation. This proves (A) also when hn>=tq. q=0 is trivial. For every subset the rank conditions are nonempty polynomial opens in the unrestricted shared parameters (K distinct, affine points, coefficient columns); by finite products of nonzero minors they can be met simultaneously. This step uses the exact dualization, not arbitrary-subspace genericity.

## 6. Realization of independent hyperplane cuts in actual normal spaces (a>=4)

Take t distinguished marks z_i the coordinate basis of Z, x_i=w_i e0+v_i e2+e3 where v_i=1/s_i, w_i=v_i f_i and s_i nonzero. Translating s nodes preserves all K. Let beta be the all-ones linear form on Z and H0=ker beta. Let G^+ have k-2 independent rows annihilating (1,U^+), interpreted as vectors of Z (all in H0). Fix a vector g0 with beta(g0)=1. Let L:Z->H0 be a linear map whose restriction to H0 is diagonalizable with distinct eigenvalues, none equal to 1. Such choices form a nonempty Zariski open in Hom(Z,H0); I-L is invertible. Use the following actual additional marked pairs:

- t-1 marks (e1+theta_l e0, z^bg_l), where z^bg_l is an eigenbasis of H0 for L|H0 with eigenvalues theta_l;
- k-2 marks (e0,G^+_l);
- one mark (e0+e1, (I-L)^(-1)g0).

Count t+(t-1)+(k-2)+1=(4-1)(t-1)+1-h=p at a=4. For each additional A row e_j (j>=4) add t-1 marks on e_j with z spanning H0, giving the correct p at any a>=4. These extra rows of a distinguished normal vanish because they also vanish at z_i with beta(z_i)=1.

At distinguished label i let r_i=H_i(e0,-), R_1=H_i(e1,-). The eigenbasis constraints and R_1(z_i)=0 give exactly

    R_1 = -r_i L + r_i(L z_i) beta.

The remaining rows e2,e3 solve the two scalar equations at every j!=i from x_i and x_j; at i all entries vanish. Their solution yields H_i(e3,z_j)=K_ij r_i(z_j). Indeed solving v_i R_2(j)+R_3(j)=-w_i r_i(j), v_j R_2(j)+R_3(j)=-w_j r_i(j) gives R_3(j)=(v_i w_j-v_j w_i)/(v_j-v_i) r_i(j)=K_ij r_i(j) with the above definitions. The G^+ marks require r_i in span(1,U^+) and r_i(z_i)=0. The last mixed mark, since beta L=0, requires exactly

    r_i(g0+L z_i)=0.

Thus the enlarged h+1-dimensional affine-form space at each distinguished i has one further independently choosable linear condition. For each i, any linear functional on this form space is represented by some vector of Z. Adding a scalar multiple of z_i to its representing vector preserves the functional and allows beta=1. As L ranges over Hom(Z,H0), the vectors g0+L z_i are independently arbitrary in beta=1. Their constraints can therefore cut out arbitrary hyperplanes of the enlarged form spaces, independently at the distinguished labels. Invertible off-diagonal K scales these to hyperplanes in the evaluated T_i. The diagonalizability and eigenvalue conditions on L are nonempty opens; any witnessed maximal-rank choices of hyperplanes are themselves a nonempty rank-open condition on L, so the conditions are compatible over C. This realizes the needed independent choices using rank-one marked factors, not by postulating generic abstract normals. Each selected normal then has dimension exactly h and evaluation at e3 is injective. Degeneracy of unselected auxiliary normal spaces at the special witness is harmless: the selected normal dimensions are minimal by the dimension count, so selected kernel charts and rank minors persist on nonempty opens in the original unrestricted pair variables; intersect also the generic dimension conditions for every unselected label. For h=t-1 use the simpler original Cauchy construction with no G constraints, t-1 background marks spanning H0 on each intermediate row; the coordinate hyperplane calculation in section 4 gives full rectangular rank directly. The h=0 case has no normal variables.

## 7. Hall--Rado selection completes the full rectangular theorem

In W=(Z*)^q let A_i=Y_i tensor T_i for the selected n labels, and assume Y_i nonzero when q>0. These spaces have dimension h+1. Inequality (A) holds for every subset. We give the precise selection argument. The elementary linear Hall--Rado lemma says independent representatives of a finite list of subspaces exist iff the dimension of the sum over every sublist is at least the sublist's size. Proof by induction: if some nonempty proper sublist is tight, choose its representatives by induction; quotient the remaining subspaces by the tight sum and apply the criterion to them (use the union with the tight list), then lift. If no proper nonempty sublist is tight, choose a nonzero vector in the last subspace and quotient by its line; every remaining sublist loses at most one dimension and the strict inequalities give the induction hypothesis. The empty and singleton cases are immediate.

Apply this to h copies of every A_i. Put M=min(nh,tq), r=nh-M. If r>0 adjoin a common auxiliary r-dimensional direct summand to all A_i; otherwise use the original spaces. For a sublist with support I, (A) plus r is at least h*|I|, hence at least its size. Choose nh independent representatives by Hall--Rado. Project off the auxiliary space; the span of their projections has dimension >=nh-r=M. For each i their h projections lie in A_i and can be extended to an h-dimensional subspace there if necessary. Via Y_i tensor -, these are independently chosen hyperplanes in T_i. Their sum has dimension M, the largest possible. Section 6 realizes these hyperplanes by the same actual marked factors and common e3 direction. Thus the evaluation rank is min(nh,tq), proving section 1. Genericity and the common-X* claim follow from the finite product of nonzero minors for all choices of selected labels; q only needs to be checked at floor and ceiling of nh/t, since deleting independent rows or adding rows gives the rest. This proves every width and complementary dimension in the stated domain without parity or divisibility assumptions.

## 8. Consequences for the independent marked-column problem

In b>=p with independent marked y_i, the initial dual kernel splits as direct sum of p copies N_i and u=b-p copies of V, with dim V=d=at-p. For b=p, partition p labels into full groups of t and one remainder n<t. Use h dummy rows per full group, then floor(nh/t) or ceil(nh/t) rows for the remainder from section 1. Every row uses the same X* and coefficients supported in its group. The independent prefix and full-span endpoint witnesses coexist generically by nonzero minor products. Thus for every q,

    delta(a,p,t;p,q)=[ph-tq]_+,

for a>=4, t>=2, p=(a-1)(t-1)+1-h, 0<=h<=t-1. There is no residual restriction t|p. For b>=p, the external component has exact removal rank min(du,tq) by F061 (p>=t,d>=t here; h=0 and d=t at possible boundary cases are allowed). Combine pure marked and pure external witnesses. If either ph or du is divisible by t, the exact formula is delta=[ph+du-tq]_+ for all q. In general the separate ceiling construction uses at most ceil((ph+du)/t)+1 dummies, independent of all dimensions. It does NOT prove general mixed carry with both residues nonzero. The prior exact RestrictionCarry theorem can lift the exact b=p formula (and the other exact cases) to any h=h0+s(t-1) whose quotient a0>=4, 0<=h0<=t-2, or a verified h0=0 case; this dependency is explicit. No assertion that the a0=3 odd-square defects have disappeared, nor a universal formula for b<p or h<0. These are additional geometric questions. The main result solves the formerly missing rectangular batch problem completely for a>=4 in the small normal range.
