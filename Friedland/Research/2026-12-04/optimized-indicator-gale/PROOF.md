# Optimized indicator-coordinate Gale bounds and an unbounded perfect family

2026-12-04 JST. Target `Arxiv.0805.3777.isGenericRank_of_le_critical`.
Start ledger blob `25ea47887058de26eda6bf6a79a9811963b387fd`. Read LEDGER_SOURCE.txt, VERIFICATION.md, RESEARCH_WORKFLOW.md and multiple-cut-gale/PROOF.md (blob `ce60231807e53e197fd3cd7c1a4c71a4fe1a6fe1`). This is a paper-level sufficient theorem for actual rank-one pairs. It depends on the preceding multiple-cut realization, not on any unproved unrestricted maximal-rank statement. No literature-priority claim; the full conjecture and its Lean formalization are open in this research.

## 1. Main theorem

Let 4<=a<=b, 2<=h<=b-2, S=a+b-2, d=S+h, r=ab-d. For r generic rank-one pairs in A x B let V denote their annihilator, dim V=d, and N_i the subspace additionally annihilating the first and second tangent arms at pair i, dim N_i=h. For any n selected labels with 1<=n<=b and any k>=1, choose ANY integer

    1<=u<=min(a-3,b-h-1), H=h+u, f=H+1, A0=a-3-u.

Then d=b+f+A0. Put b=f*m+j, 0<=j<f, T=n-k, and [x]_+=max(0,x). Define

    D0=(f-j)[k*m-T]_+ + j[k*(m+1)-T]_+,
    D1=(f-j)[(k+1)*m-T]_+ + j[(k+1)*(m+1)-T]_+,
    R(n,k)=min(n*H, k*d-max(D0,n-b+D1)).                    (1)

The enlarged normal model of the preceding multiple-cut theorem admits rank >=R(n,k), and (1) is the exact optimum over its indicator-coordinate specializations with arbitrary free graph rows. If R(n,k)>=nh for even one allowed u, then the actual generic Gale map from the direct sum of the n normal spaces to V^k is injective. There is no restriction on the size of h, the number k of Gale rows, or the remainder, other than the stated small-normal range and the sufficient inequality. The inequality need not hold for every feasible n,k. In particular, (1) is NOT an asserted upper bound on the unrestricted enlarged map.

## 2. Actual geometry used from the preceding theorem

The multiple-cut proof (section 2) realizes V=F direct_sum B* direct_sum C^A0, where F is an arbitrary f-plane in B* containing the all-ones covector beta. There are b distinguished pairs (w_i e0+v_i e1+e2,y_i), with y_i coordinate, v_i distinct, and actual background eigenbasis/mixed pairs in exactly the required number r. Before u independent cuts, the enlarged H-plane T_i is parametrized by R in F with R(y_i)=0. Its second coordinate Q satisfies

    Q(y_i)=0, Q(y_t)=K_it R(y_t) for t!=i,
    K_it=(w_t-w_i)/(v_i-v_t).

Each of the A0 further graph-coordinate functionals on T_i is freely and independently specifiable for all distinguished labels. Each h-plane N_i inside T_i can be independently obtained by u cuts. These freedoms are realized by columns of linear maps L_l:B->ker(beta); the simple-spectrum and rank-open conditions can be imposed simultaneously in their common affine parameter space over C. The preceding scalar equation calculation gives dim V=d and dim N_i=h at selected labels. Consequently nonzero rank minors of these selected normals persist in the space of unrestricted actual rank-one pairs. These are genuine geometric freedoms from the cited proof, not a hypothesis of independent generic normal planes. The previous argument works for every allowed u, not just its maximum: its background pair count is b+(a-3)(b-1)+u+(b-f)=r and dim V=b+f+(a-3-u)=d for each choice. We use this generalized statement explicitly.

## 3. Exact rank of an indicator-coordinate block

Partition the b coordinates into f nonempty groups of sizes m_l, with n_l selected labels in group l, 0<=n_l<=m_l and sum n_l=n. Let F be spanned by group indicator functions; it contains beta. Specialize w to be constant within each group, with distinct group constants. For a selected label i, the R-coordinate belonging to its own group vanishes, and each other group's scalar is free. Write G_i in C^k for its Gale coefficient column. The base enlarged map in F direct_sum B* decomposes into f independent target-group blocks. The block of group l has N_l=n-n_l columns, and k(m_l+1) rows; its column for a selected i outside l is

    G_i tensor (1, K_it for t in group l).

Every subset of at most m_l+1 of the augmented Cauchy vectors (1,K_it) can be independent: specialize all outside-group constants w_i to a common value different from w_l. The vectors become scaled Cauchy evaluations together with a constant row. For a subset of t columns, use the constant and t-1 target rows; a linear combination of the corresponding rational functions vanishing at the t distinct source nodes has numerator of degree at most t-1 and hence is identically zero. Partial fractions give independence. The source-group constants may then be perturbed to distinct values. For every subset of at most k(m_l+1) columns, assign its G_i to coordinate vectors of C^k with at most m_l+1 labels per row; the augmented Cauchy minors show independence of that subset. This proves each relevant minor condition is a nonempty rank-open condition in the shared node and G parameters. Their finite intersection is nonempty. Thus each block has full possible rank

    r_l=min(n-n_l,k(m_l+1)),

and any subset of at most r_l of its columns is independent. In particular a local kernel of dimension ell_l=N_l-r_l has every set of at most ell_l source-coordinate functionals independent: for a set of exactly ell_l, its complement is a column basis, giving an isomorphism on the kernel. No distinct-group genericity is assumed without a nonzero minor witness.

## 4. Exact optimization over all coordinate allocations

For fixed group sizes, the sum of base ranks is

    k(b+f) - sum_l [k*m_l+n_l-T]_+.

Let E0=sum_l [k*m_l-T]_+ and E1=sum_l [(k+1)*m_l-T]_+. At group l, the first min(m_l,[T-k*m_l]_+) selected labels can be assigned at no additional overflow; each further label increases overflow by one. The total no-cost capacity equals b-(E1-E0). Allocating the n labels in these no-cost positions first and then the rest is possible since n<=b. Therefore the exact minimum total overflow for these group sizes is

    E0+[n-b+E1-E0]_+ = max(E0,n-b+E1).

Both functions of integer m_l inside E0 and E1 are discretely convex. If two sizes differ by at least two, moving one unit from the larger to the smaller cannot increase either sum, by monotonicity of the first differences of [s*m-T]_+ for s>0. Iterate until the sizes are m,m+1, with counts f-j,j. This proves simultaneous optimality for both E0 and E1 and for their maximum. These balanced sizes give D0,D1 in (1). The exact best base rank is k(b+f)-max(D0,n-b+D1). Its maximum is attained by the explicit selected-count allocation above; no search over all coordinate partitions is needed.

## 5. Free graph rows attain the remaining dimension bound

Fix this base witness. Its kernel is a direct sum of local kernels of dimensions ell_l. Let q=min(k*A0,sum ell_l). Allocate q units to edges of a bipartite multigraph between target groups l and graph rows s, with degrees at l at most ell_l and at s at most k. This is possible by filling capacities until q is reached. Color each edge at group l by a selected source i outside l, with no repeated color at either endpoint. Greedy works: the list of available colors has N_l labels; if ell_l>0 then r_l=k(m_l+1), and at most (ell_l-1)+(k-1)=N_l-k(m_l+1)+k-2<N_l colors are excluded. There are no edges at ell_l=0.

For a colored edge (l,s,i), set the s-th graph functional on T_i equal to its group-l coefficient. Set unassigned functionals to zero. Since each color appears at most once at graph row s, this is well-defined. That row's Gale equations have independent G_i columns (impose their full-spark property, another nonempty open), so they extract the assigned coefficients independently. In each target-group residual kernel the distinct selected coordinate projections are independent by section 3. Thus the extra graph map on the base kernel has rank exactly q. The full rank is min(nH,base rank+k*A0), exactly (1). Conversely arbitrary graph rows cannot improve rank by more than k*A0 or exceed nH. This establishes exact optimality in the indicator model for every group partition and free graph row choice, not unrestricted optimality.

## 6. Every subset and the actual independent cuts

For fixed b,f,k,A0, the formula (1) extends to a continuous concave piecewise-linear function of real n: each D0,D1 is convex, max(D0,n-b+D1) is convex, and the minimum of the two concave functions nH and kd minus that maximum is concave. Also R(0,k)=0, as D0=k(b+f), -b+D1=k(b+f) there. Consequently if R(n,k)>=nh, then R(z,k)>=zh for all integers 0<=z<=n.

For each subset I of z of the selected labels the witness of sections 3-5 gives dimension >=R(z,k) for the sum of G_i tensor T_i. The indicator partitions and coefficients may differ between these witnesses. Every dimension inequality is a nonempty minor-open condition in the SAME parameter space of enlarged F, nodes, G, and free graph maps. This space is irreducible: F containing beta can be parametrized by its spanning matrix in a common full-rank chart, and the remaining choices by affine parameters with nonzero minors. Equivalently use matrices with first basis column beta and the normal-coordinate pivot charts; chart intersections preserve each nonempty open. Thus these finitely many subset conditions hold simultaneously for actual enlarged planes. Hall--Rado applied to h copies of each G_i tensor T_i then gives nh independent representatives, defining an h-plane in each T_i because G_i!=0. For completeness the criterion is proved by induction: a proper nonempty tight sublist can be solved first and its span quotiented out; if none exists, choose a nonzero representative for one subspace, quotient by its line, and all strict subset inequalities for the others remain sufficient. The multiple-cut realization of section 2 makes these h-planes the actual N_i, with nonzero minors and simple spectra simultaneous. This proves the theorem, including actual rank-one factor realizability. Finite-field test success is not used as a universal inference.

## 7. Global row budget and a three-parameter unbounded perfect family

For a group of n<=b labels the new sufficient test is max over allowed u of R(n,k)>=nh, or the prior balanced/full-coordinate test. Its admitted sizes form a prefix by concavity and the prior formula. For the full r labels partition into groups each satisfying one of these tests and use disjoint Gale row supports. Nonzero minors for every group can coexist on the common actual pair variables by product of nonzero polynomials. If total row budget <=K=r-c, extend the matrix to K rows and perturb to full row rank while preserving injectivity. As in the exact earlier Gale equivalence, choose Z of rank c with ker Z=rowspace G; an original dual tangent tensor is a linear map C^c->V whose values at the z_i lie in N_i and satisfy the Gale equations. A zero Gale kernel implies a full original tangent span. Dominance over C and the parameter dimension lower bound imply generic rank r when r=ceil(abc/(S+c)). The DP in explore.py uses the same restricted row menu k<=ceil(bh/d) as the prior audit; its result is sufficient and not a necessary condition for the conjecture or all possible constructions.

Take arbitrary integers a>=5, L>=3, q>=2. Put

    f=(qL+1)(a-2), b=(L-1)f, d=L f, h=qL(a-2),
    r=(a(L-1)-L) f,
    c=(q(L-1)+1)(a-2)(a(L-1)-L),
    n=qL+1, k=q, K=r-c.

These satisfy S=d-h=a+b-2, d=ab-r, 2<=h<=b-2, n<=b. Also a<=b<=c<=(a-1)(b-1): b>=a is immediate, c/b>(L-1)/L*(a-L/(L-1))>=7/3, and c<r=(a-1)(b-1)+1-h. Since r is a multiple of n, K=rq/n and Kd=rh. Thus r(S+c)=abc and r is the expected rank. Choose u=a-3, giving f=h+u+1 as above and A0=0. All f groups have m=L-1 coordinates. Assign the n labels to distinct groups, so n_l<=1. Since n-1=qL=k(m+1), every base block is surjective, and R(n,k)=kd=nh. The theorem gives an injective actual square batch. Repeat over the r/n batches using exactly K rows. Hence grank_C(a,b,c)=r for every such a,L,q.

In this orientation the prior maximal-cut balanced condition is strictly insufficient for the perfect budget: uL=L(a-3)<s=d mod h=L(a-2), f<b, and its admitted batch ratios satisfy n'/k'<=L+uL/(h-s+uL)=L+(a-3)/(q(a-2)-1)<L+1/q=d/h. The sum of those capacities is strictly below r for total K rows. The older condition a-4>=s and simple one-row grouping also fail. The conclusion is an improvement of those specific sufficient methods, not a priority claim or a statement that all other known techniques fail. Taking odd a, even L>=4, and even q gives all three dimensions odd. All dimensions, h, and q are unbounded. Examples include (5,42,105;r147), (6,56,180;r252), (5,81,231;r297), (7,255,1105;r1445).

## 8. Limitations and next structural problem

This proof optimizes the indicator-coordinate specialization exactly, including arbitrary free graph rows. It does not prove rank=min(nH,kd) for every unrestricted F. For example a failed inequality in (1) is only a limitation of the bound and not a rank defect of the tensor. Remaining tasks: show an actual perturbation of the indicator F can transfer base-kernel coordinates to deficit-group cokernels in the missing parameter range, general h>=b-1, remove the n<=b/global bounded-batch restriction, and formalize the geometry. No new Lean kernel acceptance or official PR update. See AUDIT.md for executed finite tests, including exact original Jacobian checks. Primary sources: https://arxiv.org/abs/0805.3777 and https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; shared ledger and the preceding multiple-cut proof.
