# Common hyperplane recovery with paired column supports and GM-MDS

2026-12-04 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical. M (general mathematical sufficient theorem and explicit unbounded families), C (executed exact finite-field and integer audit), Lean P (not formalized), original conjecture O. Start ledger 18aee35764a95c9e9a7d943e7834b699f35eb68b; concurrent ledger 72440d983dbc6528a8647cab2ce39c60101e7284 checked. Source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Consulted RESEARCH_WORKFLOW and VERIFICATION, split-second-order-triangular-parity blob dd268d132512aa1c1012f0e5b717b3782d20c95e, extra-arm-kernel blob 683fac80b2fbc272ba91fc6cadad7692dfdd49eb, rectangle-rank-peeling blob ac2046e6dccbef490897d85ebc5ab1b918524ac9, and concurrent extra-arm-pencil blob 3166d14cc70a378490db0f3d513a602c2b27f78e. Checked original/formal conjecture and the published GM-MDS theorem (Lovett, Yildiz–Hassibi). No exhaustive literature or all historical proofs re-audit; no literature priority claim.

## 1. A common quotient lemma for arbitrary residual dimensions

Let V_1,...,V_m be fixed subspaces of a finite-dimensional complex vector space E, each dim V_i=u_i>=Q, Q>=1. Write e_i=u_i-Q. For a generic linear map L:E->C^Q, all restrictions to V_i have rank Q. Then the subspaces V_i intersect ker L have independent sum if and only if
 dim(sum_(i in I) V_i) >= Q + sum_(i in I) e_i                 (1)
for every nonempty I subset {1,...,m}.

Necessity: L is onto on the sum for any nonempty I. Its kernel in that sum contains the independent sum of the e_i-dimensional intersections. Thus the dimension of the sum is at least Q+sum e_i.

Sufficiency: use the vector-space Hall-Rado independent representative theorem. For each i, choose e_i vector copies in V_i; for a specified t choose another Q copies in V_t. Any sublist supported on I has cardinality <=sum_(i in I)e_i + Q*1_(t in I), so (1) guarantees independent representatives. For each t, the nonzero independence minor is a polynomial in the common choices of the e_i vectors and the separate additional Q vectors in V_t. The finite product of these polynomials is nonzero. Choose all variables simultaneously so that the original e_i copies span a direct sum W and their union can be extended by Q independent vectors of EVERY V_t. Consequently W intersect V_t is exactly the e_t-dimensional selected subspace of V_t. The images of all V_t in E/W have dimension Q. A generic map E/W->C^Q is an isomorphism on every one of those images (finite nonzero minor product); its pullback L has the desired property. The existence of such an L implies the generic property: the common linear equations on direct sum V_i consisting of the individual L-restrictions and the sum map have full column rank precisely when the intersections have independent sum. A nonzero minor is an open condition. This argument also handles e_i=0 and unequal dimensions. It is an elementary directness criterion; no fictitious independence of row-by-row hyperplanes is assumed.

## 2. A simultaneous actual baseline with paired columns

Take integers a=2n, d>=2, s>=1, b=2d, c=a+2d-2+s, r0=ad. Pair first-axis rows t and t+n for t=0,...,n-1. Each first-half row marks columns j=0,...,d-1; each second-half row marks columns j+d. Label the marked points by (p,j), where p is the physical row and j=0,...,d-1 the local column. Let q be its actual marked column and qbar=(q+d) mod 2d. Let pbar=(p+n) mod a. Use actual factors
 x_(p,j)=e_p+eps*alpha_j*e_pbar,
 y_(p,j)=f_q+eps*lambda_p*f_qbar,
 z_(p,j) freely chosen,
where all alpha_j distinct and all lambda_p distinct. These may be positive integers. Unlike the earlier row-by-row coordinate specializations, these are a SINGLE global choice of x,y factors.

For eps nonzero, let H annihilate the true differential. In the limit eps=0, the ordinary three tangent arms impose vanishing of marked cells, own labels at every hole, and all labels from other marks in the same hole column. Subtract the second arm of (p,i) evaluated at y_(p,j) from the third arm of (p,j) evaluated at z_(p,i), and divide by eps*(alpha_j-alpha_i). This gives the exact equation H(e_pbar,y_(p,j),z_(p,i))=0. Its limit yields all other labels of the paired donor at each hole of pbar; the diagonal is already supplied by the ordinary first arm.

If rows p,h share a marked column q, subtract the third arm at (p,j) evaluated at z_(h,j) from the first arm at (h,j) evaluated at x_(p,j). Division by eps*(lambda_h-lambda_p) gives H(x_(p,j),f_qbar,z_(h,j))=0; the limit evaluates the h-label at the corresponding hole of p. These are actual differences, not independently chosen directions. For the pair index t=min(p,pbar), let A_t be the 2d labels from the two paired rows, and B_j be the a labels from the two corresponding columns j,j+d. Their intersection consists of two labels. Thus every hole of either paired row has exactly the required evaluations by
 S_(t,j)=A_t union B_j, |S_(t,j)|=a+2d-2=c-s.
The selected limiting equations kill the marked cells and annihilate exactly these labels at the respective holes. For generic full-spark third factors, each hole's dual residual L_(t,j) has dimension s. Consequently the selected baseline row residual is a direct sum of the d spaces L_(t,j), of dimension D=ds. This is the dimension of the selected system, not necessarily the original Jacobian. It also follows from the count abc-r0(a+b+c-2)=aD. For both rows of a pair the third-factor residual spaces at corresponding opposite holes are the same. All stated equations arise from the true tangent arms at eps!=0 by subtraction and division, with finite limits, so full rank of an augmented selected limit will lift to some nonzero eps.

## 3. Actual common evaluation spaces: a GM-MDS bound

Choose all original third factors on one moment curve: z_l=(1,t_l,...,t_l^(c-1)), with generic distinct complex t_l, where l ranges over all r0 marked labels. Identify third-factor covectors with univariate polynomials of degree <=c-1. Then L_(t,j) consists exactly of polynomials divisible by P_(t,j)(X)=product_(l in S_(t,j))(X-t_l), multiplied by any polynomial of degree <=s-1.

We use the published GM-MDS theorem of Lovett and independently Yildiz–Hassibi in its following consequence. For root sets R_i of cardinality c-1, the corresponding products of linear factors (degree c-1) are independent over the field of generic root parameters if |intersection_(i in I) R_i|<=c-|I| for every nonempty I. This is the ordinary set-system GM-MDS theorem, not a conjectural extension: for fewer than c sets pad with empty sets; an MDS-constrained polynomial basis gives independence, and a degree c-1 polynomial with c-1 distinct prescribed roots is unique up to scalar. This implication can be used over C by nonzero polynomial minors. For s>1 choose s polynomials in each L_(t,j) by adding s-1 PRIVATE auxiliary root parameters to its root set, distinct for every polynomial. These auxiliary roots are proof devices, not additional marked points or tensor factors.

For a collection of distinct base cells (t,j), intersections of their S sets have these bounds: same t, two different j, intersection=A_t of size 2d; same j, two different t, intersection=B_j of size a; if both indices vary, choose two cells differing in both, their intersection has exactly four labels (the two cross intersections of row-pair and column-pair). Thus a selection of the private-root polynomials is independent whenever its number in each cell is <=s, in each column j <=c-a, in each row-pair t <=c-2d, and total <=c-4. Indeed single-polynomial sets have c-1 roots; subsets of size>=2 in one cell share at most c-s roots; subsets involving distinct cells fall into the three cases just listed. Private root parameters add nothing to intersections of distinct polynomials. Each condition gives the required GM-MDS inequality for every sublist.

Assume D=ds<=c-2d. Write U_t=sum_(j=0)^(d-1) L_(t,j) in (C^c)^*. For any set I of m distinct pair indices, select up to min(ms,c-a) polynomials in each of the d columns, never exceeding s per cell. The row-pair constraint is automatic since each row-pair has d cells. Truncate total to c-4. This proves, simultaneously for every I at generic root parameters,
 dim(sum_(t in I) U_t) >= min(mD, d(c-a), c-4).               (2)
For m=1 the right side equals D: c-a=2d-2+s>=s and c-4>=c-2d>=D. Hence each U_t is an actual direct sum of the d hole spaces, dimension D. The finite set of nonzero minors over all chosen root systems has a nonzero product on ONE root parameter space (including private roots). The auxiliary private roots only certify independence of subspaces defined by the ORIGINAL t_l; after choosing such a common specialization the third factors use only t_l. No independence of the same generator across different residual rows is assumed.

## 4. Full Jacobian with common extra second factors

Let 2<=Q<min(a,D) be an integer. Put e=D-Q and m_max=ceil(a/Q). Assume in addition to D<=c-2d that
 e*m_max+Q <= min(d(c-a), c-4).                              (3)
Then the r=r0+Q term decomposition map has a surjective differential over C, hence generic rank <=r. In particular equality holds if r is the expected ceiling, equivalently
 Q=ceil(aD/(a+b+c-2)).

Proof: partition the a physical rows into Q nonempty groups G_i, with size at most m_max and neither pair t,t+n in the same group. Explicitly assign first-half t to residue t mod Q; assign its partner to residue (t+h) mod Q where h=n mod Q if nonzero and h=1 otherwise. If n mod Q!=0, the list consists of consecutive residues 0,...,2n-1; if zero, every group has equal size, and in either case the paired rows differ. All hypotheses including Q<a ensure nonempty groups.

For any subset of a group, its rows correspond to distinct pair indices. By (2),(3), for m>=1 rows, dim sum U_t >= e*m+Q: the bound mD>=em+Q follows from Q(m-1)>=0. Apply Section 1 to every group, using the SAME codimension-Q kernel K in (C^c)^*. Each group has a nonempty rank-open set of common quotient maps; their finite product gives one generic map L with all group intersection sums direct. Write K=ann(z_1^extra,...,z_Q^extra) using the Q rows of L as the Q actual third factors. They are independent.

Choose the extra points literally as
 x_i^extra=sum_(p in G_i) e_p,
 y_i^extra=y=sum_(q=0)^(2d-1) f_q,
 z_i^extra as above.
In particular ALL extra second factors are identical. Let F_p be a row residual of the selected baseline. Its value F_p(y,-) is the sum of its d hole covectors. By the m=1 direct-sum assertion of Section 3, this evaluation is an isomorphism from the selected row residual to U_t, not merely a projection with a hidden kernel. The first arms of every extra point impose F_p(y,z_i^extra)=0 for every p and i; thus F_p(y,-) lies in U_t intersect K. The third arm of extra point i imposes sum_(p in G_i)F_p(y,-)=0. The common-quotient directness in each group forces every term to vanish, then every F_p=0. Hence the selected augmented system has zero dual kernel; it already suffices to use FIRST and THIRD arms of the Q extras, without their second arms. All extras are held constant while eps goes to zero. The actual differences from Section 2 and nonzero-minor lift prove surjectivity of the true r-term differential at a nonzero eps. Dominance and constructibility give an open set of tensors of rank at most r, and the parameter-dimension lower bound gives equality at expected r.

This is a two-parameter geometric sufficient theorem with D-Q possibly unbounded, not an implication from only whole-row cuts for general extra-arm systems. The extra-arm-kernel counterexamples to such a general implication do not apply: here the common y-evaluation is an actual isomorphism, all first arms cut by the same generic quotient of the SAME third-factor space, and GM-MDS proves the required subset dimensions for the prescribed supports.

## 5. Unbounded expected-rank families

In all the following cases b<=a<=c<=(b-1)(a-1), so we write the sorted generic-rank format (b,a,c). These are new sufficient constructions relative to the specified baseline-only method; no claim of novelty against every prior result or literature.

(a) Even d>=4, s=1, a even with d^2<=a<=2d^2-2d. Then c=a+2d-1, D=d, Q=d/2, e=d/2. The expected Q is exactly d/2: 0<ad/(2a+4d-3)<d/2 and it exceeds d/2-1 because a>(d-2)(4d-3)/4. D<=a-1=c-2d. Further e*m_max+Q<=a+d-1<=min(d(2d-1),a+2d-5). All conditions hold:
 grank_C(2d,a,a+2d-1)=ad+d/2.

(b) Odd d>=5, s=1, a even with 2d^2<=a<=2d(d+1). Then c=a+2d-1, D=d, Q=(d+1)/2, e=(d-1)/2. Expected Q follows from a>(d-1)(4d-3)/2 and ad/(2a+4d-3)<d/2. m_max<=4d and e*m_max+Q<=(4d^2-3d+1)/2<=min(d(2d-1),c-4). D<=c-2d. Thus
 grank_C(2d,a,a+2d-1)=ad+(d+1)/2.

(c) Every d>=4, s=2, a=2d(d-1), b=2d, c=2d^2, D=2d, Q=d, e=d, m_max=2d-2. The expected extra count is ceil(4d^2(d-1)/(4d^2-2))=d. D<=c-2d, e*m_max+Q=2d^2-d<=min(2d^2,2d^2-4). Thus
 grank_C(2d,2d(d-1),2d^2)=2d^3-2d^2+d.
Its expected slack is 4d^2-2d, strictly between zero and a+b+c-2=4d^2-2. None of the three axes divides r. The residual dimension e=d is unbounded.

In particular in all three families when d>=12 the orientation (a,b,c) has b<=a<=c, b=2d, d=floor(r/a), and 0<Q<a. The preceding rectangle-rank-peeling theorem proved that a balanced pure WHOLE-DONOR map at r with these parameters cannot have full selected rank regardless of supports. The present result bypasses that particular obstruction by using the ad-point simultaneous baseline plus Q extra actual points. It does not refute the earlier obstruction, prove the generic rank in every orientation by that old method, or settle arbitrary dense formats.

## 6. Executed verification

Python/NumPy 2.3.5/Numba 0.65.1 exact modular elimination (no floating rank), primes 10007,10009. verify.py and additional.py:
- 120 constructed heterogeneous common-quotient examples, plus 320 general random/coordinate arrangements checked against ALL subset inequalities (61 positive and 259 negative), all matched, zero retries.
- 56 shared-hyperplane residual rank tests across 25 distinct oriented tensor formats, including s=2 and unbounded residual-dimension examples up to (a,b,c)=(264,24,287) and (180,20,200). Each constructs actual moment-curve labels and polynomial nullspace bases, verifies dimension, required subset sum lower bounds (all small subsets, selected subsets for larger groups), common first-arm restrictions, full group sums and transposed ranks. No retries. These are selected residual systems, not 56 dense original Jacobians.
- 4 full original Jacobian calculations at literal x,y perturbation eps=2 and the same extra second factor, for (a,b,c;r)=(10,6,15;32) and (10,8,17;42), both primes, ranks 900 and 1360 respectively. The two small-format checks are illustrative; the family proof is mathematical and not finite extrapolation.
- 676,793 arithmetic cases from (a),(b) (4<=d<=200 and all specified even a), and 10,000 cases from (c) (4<=d<=10003). All exact expected ceilings, critical inequalities and theorem premises pass. Auxiliary scan for s>1 in d=2..12, even a=2d..180, s=2..8, yields 28 qualifying formats; not a coverage fraction. A proposed nonqualifying sample (a,d,s)=(30,4,1) was explicitly skipped, not reported as a rank failure. All completed tests PASS.
- Scripts/logs in conversation archive; SHA256 verify.py 3ed2ae6eda5195d91e697388fff02bab8c97a5c5178620937c87625a2068925e; verify.log 57fbb28ac86e0785df8179a039cae25002a66c261b3d33b01db3ebff0739b986; additional.py 8a240735ff6f996626344ead49bee04be4ffb7ad1192efb6fbe4778c48def977; additional.log e1f3577fea299ff37f4875ed5b7febb11454eb17b1e28d983acfdf03e88b8709.
- Local Lean/lake absent. No new Lean formalization or official submission. All numerical counts concern stated test scope, not newly solved cases or the solved percentage of the conjecture.

## 7. Remaining problem
The simultaneous baseline is restricted to paired opposite halves and b=2d, c=a+2d-2+s. The subset bound (2) may be too small for other aspect ratios or higher s; (3) is a sufficient inequality, not a necessary one. General all-extra-arm coupling, arbitrary baseline and global routing, and the full Lean formalization remain open. No unconditional universal solution is claimed.

Sources: Friedland https://arxiv.org/abs/0805.3777 ; exact formal target https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; Left to Solve https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; Lovett GM-MDS proof https://doi.org/10.1137/20M1323345 ; independent Yildiz–Hassibi proof https://arxiv.org/abs/1803.03752 ; Hall–Rado independent representatives; pinned prior repository proofs as above.
