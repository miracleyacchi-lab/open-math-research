# First-conciseness by the lost-support detector

2026-12-10 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2. Start bed011e61774d777449adf6d2979f92645a65fad. This is a replacement of the first-conciseness subargument of odd-axis-complete-rank-strata/PROOF.md section 5, not a complete H2 proof. The larger rank-stratum estimates, incidence gates and allocation still require integration.

## Theorem (paper proof)
Let m>=3. Normalize m full own marks in 3 x m x m to (x_i,e_i,e_i), where x_i=(1,s_i,t_i) with s injective, and no three heads are collinear. Let E>=m-1. There is a nonempty Zariski open of E actual external radial pairs (y_r,z_r) such that every nonzero conormal F annihilating the m own full tangents and these E first-factor arms has no nonzero first contraction kernel. The same assertion holds if there are further full own marks among the E radial pairs (their other arms can only reduce the kernel). The bound is optimal for the entire normalized conormal with only these radial arms.

Proof. Write L_ij=x_i cross x_j. The literal three own arms imply F_ii=0 and F_ij=lambda_ij L_ij for i!=j, where lambda_ij=F(2,i,j)/(s_j-s_i). L_ij is a covector, not an independent matrix entry. If contraction by a nonzero x vanishes, lambda is supported on the off-diagonal ordered pairs whose secant contains [x].

If [x]=[x_k], no three collinear implies precisely the star support (i,k),(k,i) for i!=k. Enumerate the remaining m-1 indices cyclically, and let p->q be the cyclic successor (p!=q, since m>=3). Use one actual radial pair y=e_k+e_p, z=e_k+e_q for each p. On the star this first-arm evaluation is exactly lambda_pk L_pk+lambda_kq L_kq: the other two possible cells are absent or diagonal. L_pk and L_kq are independent since x_p,x_k,x_q are noncollinear. These m-1 probes detect every directed star coefficient, once each.

If [x] is not marked, two distinct secants through it cannot share a marked endpoint: the two lines would otherwise meet at that endpoint, or coincide in violation of no three collinear. Thus the unordered lost secants form a matching (no assumption excluding concurrency of disjoint secants is needed). If the matching is empty there is nothing to detect. If it has one edge (i,j), use the two coordinate probes (e_i,e_j),(e_j,e_i). If it has l>=2 edges (i_h,j_h), use cyclic h+1 and choose y=e_i_h+e_j_(h+1), z=e_j_h+e_i_(h+1). Only the two indicated directed matching cells contribute; the crossed cells connect different matching edges and are outside the support. Their covectors L_i_h,j_h and L_j_(h+1),i_(h+1) are independent, since distinct secants have distinct annihilator lines (no three collinear). Every directed matching coefficient occurs exactly once. This needs l<=floor(m/2)<=m-1 probes, or 2<=m-1 in the singleton case.

For each fixed star or matching, the restricted actual radial evaluation matrix on its scalar coefficients is polynomial in the common y,z variables and in s,t. We just exhibited a full-column-rank minor for each support at the given heads, padding the unused E probes. There are finitely many stars and matchings, hence the product of one such nonzero polynomial minor for each pattern is nonzero. A single tuple works for ALL patterns and therefore ALL directions [x]. This uses the actual same radial pairs, not independent directions per cell or an infinite intersection of opens. In the varying-head parameter space, each of these minors is also a nonzero polynomial, so the condition can be intersected with other nonempty polynomial opens. Any F with a nonzero contraction kernel has all lambda zero, contradiction.

Optimality within this normal form: for a fixed marked k the star subspace has dimension 2(m-1), and every external radial pair maps it into the two-dimensional annihilator of x_k. Fewer than m-1 probes have rank at most 2E, hence leave a nonzero tensor with contraction kernel x_k. This is not an obstruction to full tangents at other marks.

## Integration
The old proof assumes t>=m, r0>=3m+2, and introduces a two-plane quotient and incidence argument for first-conciseness. The replacement needs only r0>=2m-1 for that specific subclaim (E=r0-m). Do not lower the remaining gate r0>=4m-4 used to exclude nonzero rank<=2 contractions, or change later group/allocation conditions without their own audit. It removes dependency on two-plane exact local corank for the first-conciseness step. It does not prove the later low-rank exclusion or the full square theorem.

Existing Lean interfaces: TripleOwnConormal.scaled_cell/recover_last, TripleSecantGeometry.lost_disjoint/independent_edges, and the normal-form support definitions. The adjacent Lean candidate ports the exact coefficient/support bridge; its detector hypothesis remains to be discharged by formalizing the finite star/matching construction and polynomial product. The simpler scalar support fallback uses ScalarSupportDetector.simultaneous with E>=2m-2 (unmarked supports have at most m ordered cells and marked supports 2m-2). Neither candidate is a compiled proof in this run. No active imports or existing sources changed.

## Pinned sources
- odd-axis-complete-rank-strata/PROOF.md blob b4599651be74c44b1c81be732c967e5feb382652.
- TripleOwnConormal.lean blob 1419a4bd2025661c80fdfd3c581c4476eefb11f2.
- TripleSecantGeometry.lean blob e3c1cc26c395eb4fceb08ac94f8ac62257e3665d.
- ScalarSupportDetector.lean blob 13316fed40b861e9dcd3f088daec6357c73624d9.
- Official square parent definition blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc.

This is a direct formalization-oriented audit of existing proof Section 5, not a new search for arbitrary tensor constructions. No literature priority claim.
