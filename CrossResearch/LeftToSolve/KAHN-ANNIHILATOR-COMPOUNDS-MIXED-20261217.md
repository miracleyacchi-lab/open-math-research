# Kahn: exact annihilator formula, doubled permanent-rank bound, compound orthogonality, and mixed-order-five branches

> **Subsequent audit (2026-12-17):** For a minimum-order Kahn counterexample every proper independent row product is nonzero by restriction to an invertible smaller minor. Hence the doubled permanent-rank deficit is exactly one. Any minimum-order branches with deficit ≥2 discussed below are vacuous; their exclusion is not additional progress on the minimum-order problem. See [the correction and new dual-direction lemmas](KAHN-MINIMAL-DEFICIT-AUDIT-DUAL-LOCAL-20261217.md). The original text is retained for provenance.
2026-12-17 JST. New partial paper results relative to this repository. Not an arbitrary-order solution; no Lean verification or historical priority claim. The main annihilator results are independent of the earlier fixed-order paper claims.

## 1. Setup and prior work
For a field F write R_n=F[x_1,...,x_n]/(x_i^3), graded by degree. For char !=2 the permanent rank of [A A], with A invertible of order n, equals the maximum cardinality r of a subset of rows whose linear-form product is nonzero in R_n. Indeed the coefficient of a monomial with exponents 0,1,2 multiplied by the product of the exponent factorials is the corresponding permanent with repeated columns. Char2 is already covered by determinant=permanent, and char3 by Frobenius invariance of the cube ideal.

Sources:
- Kahn's original formulation in DeVos, Matrix Choosability, JCTA 90 (2000), 197–209, Conjecture 3.3, DOI 10.1006/jcta.1999.3026, https://www.openproblemgarden.org/op/the_permanent_conjecture . Official arbitrary-order target https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2 .
- Yu's lower bound and the equality theorem of B. Kisley and B. Shader, Matrices whose permanent rank equals half their rank, Commun. Optim. Theory 2025 (2025) 49, Theorems 1.3, 4.8, 4.9, https://cot.mathres.org/issues/COT202549.pdf , DOI 10.23952/cot.2025.49. Read the rectangular equality statement; it is used below in one mixed-order-five branch, not claimed as new.
- Yu, The Permanent Rank of a Matrix (Part Two), https://www.preprints.org/manuscript/202603.0035 (2 March 2026), A1 and A2.
- Cinna Davis/Codex, characteristic-zero Saxton–Yu proof claim of 14 December 2026, https://itsdavis.com/solved-conjectures/results/saxton-yu/proof/ . No independent external refereeing or Lean verification indicated. Its logarithmic-complex contraction divides by positive integers, so it cannot simply be transferred to arbitrary characteristic p. Not used in the proofs below.
- Previous local files: KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md (blob b044f3e72b28e796707161b39a0579711e793de0), the Wilson-based power-kernel identity; KAHN-RANK-ONE-FOUR-ROW-HASSE-20261217.md (blob 2b948f09e7ed70ab72387ed01e5117d345e90485), Hasse/permanent rank constraints; KAHN-MIXED-FOUR-RANK-ONE-CLOSURE-20261217.md (blob 901e18950704fc354dd205e7bc7c20949072b3cb), prior mixed-four paper proof and inverse-support expansion. Order-seven paper claim (blob 0a3fa4ef06e678d559c3ec567b2ccb871a2e8c7a) not independently reaudited.
- Wilson, A Diagonal Form for the Incidence Matrices of t-Subsets vs. k-Subsets, European J. Combin. 11 (1990), 609–615, Theorems 1–2, DOI 10.1016/S0195-6698(13)80046-7. The prior power-kernel identity is only needed in Sections 5 and 7, not the main rank bound.

Targeted searches did not establish priority of the following exact formulations. No priority claim. We distinguish the original ordinary perrank(A) from the doubled perrank([A A]) throughout.

## 2. Exact annihilator formula (any field and variable capacities)

Let C=F[x_1,...,x_k,y_1,...,y_s]/(x_i^(c_i+1),y_j^(b_j+1)), with positive integer capacities c_i,b_j. Let U be the span of x_i-l_i(y), i=1,...,k. Put B=F[y]/(y_j^(b_j+1)) and

    G_i=sum_(a=0)^c_i x_i^a l_i^(c_i-a).

Then
    Ann_C(U) = { (prod_i G_i) H : H in B, l_i^(c_i+1) H=0 for all i }.       (1)

The parametrization is injective. In the homogeneous degree-r part H has degree r-sum c_i (a negative degree is zero).

Proof: in the single pivot variable x_i, write f=sum_(a=0)^c_i x_i^a f_a. The coefficient equations for (x_i-l_i)f=0 give f_(a-1)=l_i f_a for 1<=a<=c_i and l_i f_0=0. Therefore f=G_i f_(c_i) and l_i^(c_i+1)f_(c_i)=0. Every l_i depends only on the nonpivot variables y. Iterating, equivalently taking the coefficient of the highest power of each pivot, gives H and the stated conditions; no cancellation is used. Conversely (x_i-l_i)G_i=x_i^(c_i+1)-l_i^(c_i+1)=-l_i^(c_i+1) in C, so every displayed element is annihilated by U. The coefficient of prod x_i^c_i in (prod G_i)H is exactly H, proving injectivity.

For a general k-dimensional subspace of linear forms, use ordinary Gaussian elimination to find k pivot coordinates x_i and solve its basis equations as x_i-l_i(y). This changes only the chosen basis of U, not the variable coordinates; hence it is valid in the monomial quotient. In the cube case c_i=b_j=2 and
    G_i=x_i^2+x_i l_i+l_i^2,     deg H=r-2k.                         (2)

## 3. Doubled permanent rank: all fields, all dimensions

Theorem A. For every invertible n-by-n A over any field,
    perrank([A A]) >= ceil(2n/3).
For char2 this follows from the determinant. Otherwise take r=perrank([A A]) and choose r rows with nonzero product f in R_n. Every remaining row annihilates f by maximality of r. Their span U has dimension k=n-r by independence of all rows. Formula (2) gives nonzero H of degree r-2k, hence r>=2k, i.e. 3r>=2n. This holds for every matrix and is not an induction on Kahn.

This bound concerns the doubled matrix, not Yu's ordinary perrank(A)>=rank(A)/2. It is not a proof of full doubled permanent rank.

## 4. Minimal-counterexample strengthening: no short vector in the complementary annihilator

Work in an algebraically closed field of char !=2,3 and suppose n is the smallest order of a Kahn counterexample over this field. Extension to an algebraic closure preserves a vanishing product and invertibility, so this is a legitimate reduction when searching for a counterexample; we do not claim that minimality over an arbitrary smaller field automatically persists after extension. Take r,f,U,k as in Section 3; k>=1. In fact the proof below applies to any nonzero product of r<n of the independent rows annihilated by the span of the other n-r rows.

Theorem B. Every nonzero member of U has at least three nonzero coordinate coefficients.

Proof. Let the pivot basis of U be x_i-l_i(y), and let the f rows have coefficient matrix [B_x B_y] in these variables. Write D(t_1,...,t_k) for the determinant of their r-by-r restricted coefficient matrix after x_i -> t_i(y), where each t_i is an arbitrary linear form on the r remaining coordinates. Then D(l_1,...,l_k)!=0 because quotienting by U maps the selected independent rows to a basis of the quotient linear space. D is affine in the coefficient vector of each t_i separately: changing t_i changes the restricted matrix by an outer product B_x[:,i] t_i^T, so in the determinant expansion any term using two columns of that rank-one update vanishes. In particular, if D is zero for all combinations t_i in {0,y_1,...,y_r} in a collection of slots, then it is zero identically in those slots. These choices are valid cube-algebra substitutions.

Suppose some pivot l_i=0. Fix t_i=0. Every cube-compatible specialization of the other pivots in the above finite sets sends f=(prod G_i)H to zero because G_i=x_i^2 is killed. The restricted r rows must be dependent by the smaller-order Kahn theorem over the same algebraically closed field. Thus all those determinants vanish, and separate affine interpolation gives D(l_1,...,l_k)=0, contradiction.

Suppose some l_i=a y_j with a!=0. Fix t_i=c y_j. The specialized factor G_i is (c^2+ac+a^2)y_j^2. The quadratic in c has two distinct roots over the algebraic closure (discriminant -3a^2!=0). At either root, for every cube-compatible specialization of other pivot slots, f maps to zero, so D vanishes by lower-order minimality. For each such choice, D is affine in c, hence vanishes identically in c. Evaluating c=a and interpolating in the remaining slots gives D(l_1,...,l_k)=0, contradiction.

Finally if U contained a support-one form, the corresponding coordinate has zero image in the quotient linear space and can be selected as a pivot with l_i=0. If it contained a support-two form and neither coordinate had zero image, their images would be nonzero proportional. Choose a coordinate-image basis containing one of them; the other is a pivot with l_i proportional to that single retained coordinate. If either image is zero, both are zero and the support-one case applies. Thus a short form in U always gives one of the forbidden pivot forms. QED.

## 5. Exclude the two boundary ranks and constrain all quotient matroid circuits

Theorem C. In the setting of Section 4, if n>=5 then
    r >= 2k+2,
    equivalently r >= ceil((2n+2)/3).

Proof. Let d=r-2k=deg H>=0. If d=0 then H is a nonzero scalar, so l_i^3=0 in the root cube algebra. In char !=2,3 this forces support(l_i)<=1: for two active variables the coefficient of y_a^2 y_b is 3 l_(ia)^2 l_(ib)!=0. This violates Theorem B.

If d=1, H is a nonzero linear form. For any l with at least three active variables, multiplication by l^3 on degree one is injective in the cube algebra in the current characteristics. One elementary proof: if N outside the support is nonzero, its outside degree-one component of l^3 N is nonzero. On the support, normalize l=sum y_i; for each triple restrict to its three variables. The coefficients of y_i^2 y_j^2 in l^3 N are 3(N_i+N_j); comparing the three pairs on each triple forces all N_i=0 (char!=2,3). Thus no nonzero H is possible if any l_i has support>=3. Every l_i has support exactly two by Theorem B. For l=a y_j+b y_m (a,b!=0), multiplication by l^3 on linear forms has kernel precisely F(a y_j-b y_m): the outside-degree-one argument still applies, and direct multiplication yields coefficient 3ab(b N_j+a N_m) at y_j^2 y_m^2. Therefore all the l_i use the same two variables and are proportional, because their common kernel contains H!=0. If k>=2, a nonzero linear combination of two pivot equations cancels their proportional l_i and leaves a support-two element of U, contradiction. If k=1 and d=1, then r=3 and n=4, excluded by the n>=5 assumption. This proves the bound.

Theorem D. More generally suppose char0 or char p>d+3. In any pivot basis of U, every l_i has support between 2 and d+1. Indeed the lower bound follows from Theorem B. If support s_i>=d+2, the Wilson-based cube multiplication theorem of KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md says multiplication by l_i^3 on degree d is injective: 2d+3<=2s_i, and in positive characteristic p-3>d makes the stated kernel l_i^(p-3) R_(d-p+3) zero. Extra variables are handled by multidegree decomposition. This contradicts l_i^3 H=0, H!=0. In particular for d=2 and char0 or p>=7, every pivot right-hand side uses exactly two or three root coordinates. In char5 at d=2, if s_i>=4 then the same kernel theorem gives H=c l_i^2 with nonzero c, another necessary condition.

Equivalently, define the vector matroid of the n coordinate images in the r-dimensional quotient of the space of linear forms by U. It is simple (no zero images or proportional pairs) by Theorem B. If char0 or p>d+3, all its circuits (minimal dependent coordinate sets) have size between 3 and d+2. For any circuit C choose a coordinate-image basis extending C minus one element; the remaining element is a pivot whose unique expansion in the basis uses precisely |C|-1 coordinates, all with nonzero coefficients. Apply the support bound above. This is a general structural restriction, not an assertion that all such matroids have been eliminated.

## 6. Compound orthogonality: exact inverse obstruction in arbitrary degree

For 1<=j<n let C_j(A) denote the square matrix indexed by j-subsets of rows and columns, with entries per(A[I,S]). Let J_j denote the permutation matrix pairing row index I of size j with its complement I^c of size n-j. Write D_j(V), V=A^(-1), for the block of the ordinary degree-j polynomial substitution matrix of V indexed, both as source and target, by the monomials of degree j that have at least one exponent >=2. Use the row convention: the row for exponent alpha consists of the coefficients of the product of row-linear-forms to powers alpha. No division by factorials is used. Its size is binom(n+j-1,j)-binom(n,j).

Theorem E. For every invertible A and every j,
    nullity C_j(A) = nullity D_j(A^(-1)).                        (3)
If [A A] has no nonzero maximal permanent, then
    C_j(A)^T J_j C_(n-j)(A)=0,
    rank C_(n-j)(A) <= nullity D_j(A^(-1)).                      (4)

Proof of (3): the substitution matrix M_j(A) on all degree-j monomials is invertible with inverse M_j(A^-1). In the squarefree/repeated split its squarefree principal block is C_j(A). For any invertible block matrix M on E direct sum F, the kernel of its E-to-E block maps isomorphically to the kernel of the F-to-F block of M^-1: take x in E with Mx in F, and send x to Mx; the inverse sends y to M^-1 y. The convention of row rather than column vectors changes only transposition. This proves (3) over every field.

Proof of (4): the (S,T) entry of the displayed product is
    sum_(|I|=j) per(A[I,S]) per(A[I^c,T]),
the Laplace expansion of the permanent of the n columns selected from [A A] using S from its first copy and T from its second. In fact for every A it is 2^|S intersect T| times the bounded coefficient of the row product at exponent 1_S+1_T, by ordinary polynomial expansion. Vanishing of the matrix gives inclusion of the image of J_j C_(n-j) in ker C_j^T, whose dimension is (3). This proves the rank bound.

At j=1, the right side is zero (no repeated monomials), hence all (n-1)-minors vanish in a counterexample. At j=2, D_2(V)=W=(V_ab^2), so
    rank C_(n-2)(A) + rank(V^[2]) <= n.
This is a strict quantitative strengthening of the previous inverse-square singularity obstruction. At j=3 the repeated block has size n^2 (n cubes and n(n-1) monomials of shape 2+1), and gives the exact analogous constraint. The individual matrix ranks of C_j and the maximum nonzero permanent-minor size are different notions; do not conflate them.

The same proof applies when one designated column of A is not duplicated. Let A^omit denote A without that column. Replace C_(n-j)(A) in (4) by its column submatrix indexed by (n-j)-subsets excluding the designated column, equivalently the rectangular compound C_(n-j)(A^omit). The identity still holds for the corresponding maximal permanents in [A A^omit]. In particular a failure of the one-square mixed conjecture in characteristic !=2 implies
    C_(n-1)(A^omit)=0,
    rank C_(n-1)(A)<=1,
    rank C_(n-2)(A^omit) + rank W <= n.
The middle inequality uses j=n-1 and rank C_1(A^omit)=n-1 in the orthogonality product. The mixed constraints are exact; they do not settle the singular W branch in all orders.

Combining the ordinary (n-1)-minor vanishing with Yu's bound and Kisley–Shader's equality classification (Theorems 4.8–4.9) gives another restriction for an ordinary counterexample: ceil(n/2)<=perrank(A)<=n-2, with perrank(A)>n/2 if n is even. The equality case is monomial-equivalent to a direct sum of 2-by-2 matrices [[1,1],[1,-1]], each of which has nonzero doubled permanent (take the two copies of either column, permanent 2). The direct sum does as well. Thus the ordinary and doubled perrank bounds can be combined, but they constrain different matrices.

## 7. Mixed-square/cube statement: new positive-characteristic branches

The target mixed conjecture is nonvanishing of prod of n independent forms modulo (x^2,y_1^3,...,y_(n-1)^3). Write L_i=alpha_i x+m_i(y). The m_i span n-1 dimensions and have a unique relation lambda up to scalar. Independence requires sum lambda_i alpha_i!=0. If that relation has support one, one restriction is zero, and coefficient of x gives a nonzero product by the lower-order Kahn theorem. If it has support two, scale the proportional restrictions to M,M, with remaining independent U_1,...,U_(n-2) completing M to a basis. We prove the weighted nonvanishing M^2 prod U_i!=0 in these new ranges, which is sufficient since it is the x-degree-zero part of the original mixed product.

### 7a. Arbitrary order, full support M and n<=p+1 in characteristic p>=5 (or any n in characteristic zero)

Let s=n-1, Q=prod U_i, deg Q=n-2. Normalize M=sum y_j and use the previous power-kernel theorem on the cube algebra: 2(n-2)+2=2s. If char0 or p>n, multiplication by M^2 is injective, so the claim follows from nonvanishing of Q. This uses the lower-order Kahn theorem for the n-2 independent forms (with ambient s>=n-2), when it is available, e.g. in a minimal-order analysis. Such nonvanishing must be assumed here; injectivity alone does not prove Q!=0.

For n=p,p+1, in addition to assuming Q!=0, suppose M^2Q=0. Then Q=M^(p-2)N with deg N=n-p equal to 0 or 1. Let v be dual to M in the basis M,U_i; then M(v)=1, D_v Q=0 in the ordinary ring. Ordinary derivatives send the cube ideal into the square ideal. In the square-zero algebra B on s variables we get
    M^(p-3)(-2N+M D_v N)=0.
If n=p, N is a scalar and M^(p-3) has a nonzero squarefree coefficient, so N=0. If n=p+1, multiplication by M^(p-3):B_1 -> B_(p-2) is injective by Wilson's formula (diagonal factors p-2 and 1, with s=p and factorial (p-3)! nonzero). Therefore -2N+M D_v N=0 already as a linear form. Applying D_v gives -D_v N=0 and hence N=0. Contradiction. This extends the circuit-size-two mixed exclusion in the stated ranges conditional on the smaller-order nonvanishing. No arbitrary n beyond these ranges claimed.

### 7b. Mixed order five, circuit size two, all support sizes

In four remaining variables take independent M,U,V,W. We show M^2 UVW!=0 in the cube algebra in char !=2,3. For support four this is the preceding proof with n=5 (char5 case or injectivity), with Q!=0 by the known three-form theorem (also follows from singular-locus reasoning for a diagonal cubic after restriction to an invertible three-column minor). For support one scale M to y_1; coefficient at y_1^2 is the product of three independent restrictions in the other variables, nonzero.

For support three, M omits a variable w. At least one of U,V,W involves w by independence. The coefficients of w and w^2 in M^2 UVW have local degrees respectively 2 and 1 before multiplication by M^2. The map is injective on both degrees by the power-kernel theorem (2d+2<=6 and p>=5). Therefore the w and w^2 coefficients of UVW must vanish as ordinary polynomials, since their degrees in the other variables are <=2. If exactly one or two factors involve w, their highest w coefficient is nonzero by the polynomial domain property, contradiction. If all three involve w, normalize their coefficients of w to 1 and write w+N_i. The coefficient equations give sum N_i=0 and sum_(i<j) N_i N_j=0. Substitute N_3=-N_1-N_2; then N_1^2+N_1N_2+N_2^2=0. Over the algebraic closure the binary quadratic factors and the ordinary polynomial domain forces N_1,N_2 proportional (including the zero case). Thus the three forms span at most two dimensions, impossible.

For support two, split into two active variables and two outside variables Y. Multiplication by M^2 is injective in active degrees 0,1 (Wilson or determinant 3 in degree one). Hence every coefficient of UVW of outside degree 2, and every bounded coefficient of outside degree 3, vanishes. The outside restrictions of U,V,W have rank two since M omits both outside coordinates. If exactly two of them are nonzero, the top outside degree-two component is a product of these restrictions and a nonzero active linear form, impossible. If all three are nonzero, their product is a pure diagonal binary cubic since all bounded degree-three coefficients vanish. Both diagonal coefficients must be nonzero (otherwise factorization forces rank one). In char!=3 the binary cubic has no repeated linear factors, as its two partial derivatives have no common nonzero zero. Its three factors are therefore pairwise nonproportional. The outside degree-two equation is sum_i N_i prod_(k!=i) m_k=0, with N_i the active parts and m_i the nonzero outside restrictions. Evaluate at a nonzero point in ker(m_i) to force N_i=0 for every i. Then U,V,W lie in a two-dimensional outside space, contradiction. This closes circuit size two without any support assumption.

### 7c. Mixed order five, invertible inverse-square branch

Suppose mixed nonvanishing fails at n=5 and W=(A^-1)^[2] is invertible. Section 6 gives C_3(A^omit)=0, so perrank(A^omit)<=2. Since A^omit has rank 4, Yu's bound gives equality 2. By the rectangular equality classification, Kisley–Shader Theorem 4.9, A^omit is monomial-equivalent to a direct sum of two P2 blocks bordered by a zero row. Thus one original row is supported only in the designated square variable x. The coefficient of x in the mixed product is a nonzero scalar times a product of four independent restricted forms in the other variables. This is nonzero by the preceding mixed-four theorem (which implies the ordinary four-form theorem). Contradiction. No use of the full seven-form paper chain.

Together these prove that a hypothetical mixed order-five counterexample in char>=5 or char0 must have a restriction circuit of size 3,4,or5 and a singular W. Characteristics 2 and 3 already satisfy the one-square mixed statement in all orders by the previous determinant/Frobenius proof. The remaining circuit and singular branches are not solved.

## 8. Actual checks, limitations, and next targets
Executed two standard-library Python scripts in the current container, with exact modular arithmetic:
    compound rank/identity cases 288 PASS; mixed-column inequalities 1272 PASS
    weighted independent basis cases 1104 PASS
    annihilator dimension identities 432 PASS
    linear annihilator classifications 360 PASS
Total 3456 recorded checks (counts are distinct assertions/cases by the categories, not a number of universally proved matrices). The checks corroborate, but do not replace, the proofs. Script/log hashes:
    e4e4ddb9cbdb299bb4e06ff0f9663013362bdbf8fff78392e53d106f43af5d73  check_compound_and_mixed.py
    79c54cf0883e25214686a1f419c725627aa2278aeee39c73cd7336191112e470  check_compound_and_mixed.log
    eab657df2da36c84170375626535f2a4ecf059a8e456bea60b71d32796c62c34  check_annihilator.py
    5c49c6c8b7b10b8a46a38caddbe6d433f63f53f277b482b5c5505c8a0c8e7b2f  check_annihilator.log

Next mathematical targets: classify the possible degree-d multipliers H under all cube constraints and the determinant specialization method; in particular d=2 and the support/circuit cases of Theorem D, plus the char5 large-support exceptional squares; combine quantitative compound ranks and low-order support expansion with these constraints; close the mixed order-five circuit sizes 3–5 in the singular inverse-square branch. These are precise remaining problems, not a claim that the full conjecture follows already. No Lean checker, no upstream submission, no full recertification of earlier fixed-order paper claims, and no historical priority claim.
