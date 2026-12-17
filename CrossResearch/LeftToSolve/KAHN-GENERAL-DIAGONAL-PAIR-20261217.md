# Kahn: general-prime diagonal pair constraints at n=p+2 and inverse-square differential obstruction
2026-12-17 JST. Partial paper results. Not an arbitrary-order proof, not Lean-checked, no claim of historical priority.

## Setup
Let p>=5 be prime, F any field of characteristic p, R_m=F[x_1,...,x_m]/(x_i^3), m=p+2. Put L=sum x_i, M=sum a_i x_i, D=sum d_i x_i^2. Write h=max multiplicity of the a_i. We analyze L^(p-1) M^(p-1) D=0 in R_m. Previous dependencies: KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md (blob b044f3e72b28e796707161b39a0579711e793de0), exact two-form criterion when the ambient support is >=p; KAHN7-DENSE-CHAR5-DIFFERENTIAL-20261217.md (blob 4eb3aeef6dcb79a2d8e8b30a01ed3e243c38085b), diagonal reduction at n=p+2. Existing KAHN-INVERSE-RANK-ONE-BLOCK-20261217.md (blob c8f5f72486cb928c2f154dd108009e22f434b5be) was read; it concerns different inverse-support restrictions. The order-seven paper proof was not independently reaudited.

## Theorem A (general diagonal pair constraints)
1. If h >= (p+3)/2, let S be a largest equal-ratio group with value a, T its complement of size t, b_i=a_i-a for i in T. The exact kernel on diagonal quadratics is:
   - t <= (p-3)/2: every D.
   - t = (p-1)/2: precisely D supported on T.
   - t = (p+1)/2: precisely D supported on T with sum_(i in T) d_i/b_i^2=0.
2. If h <= (p+1)/2, every d_i on a repeated ratio is zero.
3. If h=(p+1)/2 or h<=2, the kernel is zero.
4. More generally, under h <= (p+1)/2, if the number of distinct ratios is >=(p+5)/2, or if there are at most one singleton ratio, the kernel is zero. The condition on distinct ratios can be relaxed for each singleton k to the number of distinct ratios outside k being >=(p+3)/2.

All statements apply over arbitrary extension fields, not just F_p.

### Elementary multiplication facts
For a full-support form A on s variables, normalize it to sum x_i. For an exponent tuple of total p+1, each entry <=2, the coefficient of A^(p-1) D is a nonzero common multinomial scalar times the sum of d_i over indices with exponent 2. In particular, choosing a subset of (p+1)/2 variables and giving all exponent 2 shows that when s >= (p+3)/2, vanishing forces all d_i equal by comparing such subsets, then zero because (p+1)/2 is nonzero in F. When s=(p+1)/2 the sole top coefficient imposes exactly sum d_i=0; for s=(p-1)/2 the degree exceeds capacity and all D are allowed. With a non-normalized form, replace d_i by d_i/A_i^2.

Also for s >= (p+1)/2 the kernel of A^(p-1) on linear forms is exactly F A. For any subset of (p+1)/2 variables use degree-p exponents with one exponent 1 and all other exponents 2. The coefficient of A^(p-1) V is a nonzero scalar times sum e_i V_i after normalization. Comparing choices of the exponent-1 index forces all coefficients on the subset equal; subsets connect all indices. The converse follows from A^p=0. Finally when s=(p+1)/2, multiplication by A^(p-2) on diagonal quadratics is injective: the same degree-p exponent pattern yields a nonzero scalar times the sum of d_i on the (p-1)/2 indices with exponent 2. Comparing the missing index forces all d_i equal, then zero.

### Proof of A1
Shift M to U=M-aL without changing L^(p-1)M^(p-1), since L^p=0 by Frobenius. Write L=A+C (sum on S,T), D=D_S+D_T. If t <=(p-3)/2, U^(p-1)=0 by exponent capacity. Otherwise U^(p-1)!=0 by a bounded monomial with invertible multinomial coefficient. Compare S-degree p+1 of L^(p-1)U^(p-1)D: it is A^(p-1)D_S tensor U^(p-1), so D_S=0 by the preceding fact. Compare S-degree p-1: A^(p-1) tensor U^(p-1)D_T, giving the stated necessary condition. It is sufficient since U^(p-1)D_T=0 directly.

### Proof of A2
Select any two indices carrying an equal ratio a and take S to be just these two (not necessarily the entire ratio group). T has p indices. Shift M by aL, writing U supported on T (some coefficients may be zero). On T the two-form theorem previously proved gives C^(p-1)U^(p-1)!=0: the maximum ratio multiplicity is <=(p+1)/2. The S-degree-two equation is
 D_S tensor C^(p-1)U^(p-1) + binom(p-1,2) A^2 tensor C^(p-3)U^(p-1)D_T=0.
Project the first tensor factor onto degree two modulo F A^2. The nonzero second factor forces D_S proportional to A^2. But D_S is diagonal and A^2 has nonzero mixed coefficient 2, hence D_S=0. Repeat for any repeated index.

### Proof when h=(p+1)/2
Choose S the entire largest ratio group, T of size (p+3)/2. The shifted U is fully supported on T and not proportional to C (otherwise the larger group T contradicts maximality). Compare S-degree p:
 (p-1) A^(p-2)D_S tensor C U^(p-1)=0.
The linear-kernel fact gives C U^(p-1)!=0, and the diagonal injectivity fact yields D_S=0 (also follows from A2). S-degree p-1 then implies U^(p-1)D_T=0; T has enough variables for diagonal injectivity. Thus D=0.

### Singleton exclusion using interpolation (A3,A4)
Fix singleton target k. Suppose the p+1 other entries have >=(p+3)/2 distinct ratios. Select a set V of (p+3)/2 indices carrying distinct values and keep the other indices F0 fixed, of size (p-1)/2. There exist two distinct indices i,j in V such that for the remaining p-1 indices T outside {k,i,j},
 [z^(p-1)] prod_(l in T)(1+a_l z)^2 !=0.
Proof: put r=(p-1)/2, so |V|=r+2 and |F0|=r. If all choices vanish, the displayed coefficient of degree 2r vanishes for F0 plus every r-subset of V. Fix an (r-1)-subset and vary the last ratio over the three remaining distinct values. The coefficient is a polynomial in that ratio of degree <=2, with leading coefficient the degree-(2r-2) coefficient of the fixed factors. Three roots imply that coefficient vanishes. Repeat with subset size r-2 down to 0 and coefficient degree 2r-4 down to 0; at each step at least three distinct choices remain. This contradicts the constant coefficient 1 of the factors on F0.

Map x_j -> t x_i with t=(a_k-a_i)/(a_j-a_k). Then 1+t !=0; the merged variable has ratio a_k after scaling by 1+t. This is a valid cube-algebra map. The diagonal form remains diagonal and its coefficient d_k is unchanged. In the new variables use S equal to the merged coordinate and k, with complement T of size p-1. Shift M by a_k L. The factor C^(p-1)U^(p-1) on T is nonzero: its top coefficient is the nonzero coefficient from the preceding interpolation times the invertible multinomial scalar. Shifting all ratios by a_k leaves this pair product unchanged by C^p=0. Now the same S-degree-two projection as in A2 forces d_k=0. This argument proves the stated per-singleton criterion.

If there are no singleton ratios, A2 already yields D=0. If exactly one singleton k remains, D=d_k x_k^2; multiplication on the remaining p+1 coordinates by the two powers is nonzero by the previous two-form theorem since their maximum ratio multiplicity <=(p+1)/2 and (p+1)-h >=(p-1)/2. Therefore d_k=0. For h<=2, the odd number p+2 of entries has an odd number of singletons. If at least three singletons, deleting any one leaves at least (p+3)/2 distinct values; apply interpolation. This also covers h=1. Finally if total distinct count >=(p+5)/2, deleting any singleton leaves sufficient distinct values. QED.

## Consequences and remaining problem
For a putative smallest counterexample of order p+2 with a dense row L, the previous differential reduction gives Q=L^(p-1)D!=0 and d_j v_j=c for the dual vector v to L. For each other row M, multiplying by M^(p-1) gives the pair equation of Theorem A. Thus no companion can have h<=2, h=(p+1)/2, or h<= (p+1)/2 and at most one singleton or the above sufficiently many distinct ratios. For the intermediate multiplicity groups, all nonzero d_j are confined to singleton ratios and those singletons must fail the interpolation criterion. For high multiplicities the exact kernel is given by A1. This narrows the p>=7 diagonal problem, but does NOT prove n=p+2 in general, and does not eliminate no-dense-row cases. For p=5 this recovers the exact earlier classification, since the cases exhaust all h.

## Theorem B (arbitrary-order inverse-square obstruction)
Let F have characteristic different from 2,3, A invertible n-by-n, P=prod_i L_i in the ordinary polynomial ring, and suppose P belongs to I_3=(x_j^3). Write V=A^(-1), B=F[x]/(x_j^2), and W=(V_(ji)^2)_(j,i), the entrywise square of the inverse matrix. For each S subset [n] of size n-2 define H_S to be the span of the rows of W indexed by S. The coefficients
 c_(j,S) = [x_j^3 prod_(k in S minus {j}) x_k] P for j in S
 satisfy sum_(j in S) c_(j,S) W_(j,*)=0.
In particular, if the rows of W indexed by S are independent, every such coefficient vanishes. If W is invertible, all (n-2)-row by (n-2)-column permanents of A are zero.

Proof. For distinct coordinate indices j,k, ordinary partial_j partial_k P lies in I_2 because every cube generator loses at most one power. In B the Hessian is therefore diagonal, with entries H_j=partial_j^2 P mod I_2. The only monomials of P contributing to H_j have exponent 3 at j and exponents <=1 elsewhere, since P is in I_3 and any exponent >=4 at j leaves at least a square after two derivatives. Thus H_j=6 sum_(S contains j, |S|=n-2) c_(j,S) prod_(k in S) x_k. Each column v_i of V is dual to L_i and D_(v_i)^2 P=0 as an ordinary polynomial (P is multiaffine in row coordinates). Mod I_2 this says sum_j V_(ji)^2 H_j=0. Compare the squarefree monomial indexed by S and divide by 6. If W is invertible, all H_j vanish; all coordinate second derivatives vanish in B. In particular D_(v_i)D_(v_l) P for distinct i,l vanishes in B. This derivative is exactly the product of the n-2 remaining rows. Its squarefree coefficients are the corresponding permanents of A, proving the claim.

This gives a necessary inverse-matrix condition and a useful dichotomy: if some order-(n-2) permanent is nonzero in a hypothetical counterexample, W must be singular; more precisely at least one of its (n-2)-row subfamilies is dependent. It is not a proof that W must always be singular; both branches need analysis.

## Verification and sources
Actually executed an exact modular NumPy coefficient-matrix regression in the current container: 48 sampled ratio tuples in F5 and 64 in F7 (eight for each initial multiplicity h=2,...,p+2, seed 17); every high-multiplicity rank prediction, middle multiplicity injectivity, and repeated-coordinate nullspace exclusion passed. This is finite supplementary testing, not extrapolation to extensions. No Lean execution or official submission. The earlier independent arbitrary-order paper results remain unchanged.

Original problem: https://www.openproblemgarden.org/op/the_permanent_conjecture ; formal target https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2 . Related literature: Kirkup, Trans. AMS 360 (2008), 3591–3619, https://www.ams.org/tran/2008-360-07/S0002-9947-08-04340-7/ ; Wilson, European J. Combin. 11 (1990), 609–615. The claimed characteristic-zero result dated 2026-12-14 https://itsdavis.com/solved-conjectures/results/saxton-yu/audit/ is separate and unused. Limited literature search did not establish historical novelty of the diagonal or inverse-square results.
