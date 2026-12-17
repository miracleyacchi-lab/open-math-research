# Kahn: minimal-deficit correction and local dual-direction obstruction
2026-12-17 JST. Partial paper results, an explicit correction of the research strategy, and exact finite regression. No full arbitrary-order solution, Lean verification, or historical priority claim.

## 1. IMPORTANT AUDIT: the doubled permanent-rank deficit of a minimum-order counterexample is exactly one

Let R_n=F[x_1,...,x_n]/(x_i^3). In characteristic different from 2, the nonzero bounded coefficients of a product of selected row-linear forms are equivalent to nonzero corresponding permanents in the doubled matrix, because the scaling factors are products of 0!,1!,2!. In characteristic 2 the original Kahn conjecture follows from determinant=permanent. In characteristic 3 the cube ideal is invariant under linear changes by Frobenius.

Suppose n is the smallest order of a Kahn counterexample over a fixed field F, and A is such an invertible n-by-n counterexample. Then every product of r<n independent forms in ANY ambient dimension m>=r is nonzero in R_m. Otherwise choose r columns giving an invertible minor of their coefficient matrix, set the other variables to zero, and obtain a counterexample of order r. Consequently every proper subset of the rows of A has nonzero product, and

    perrank([A A]) = n-1.

In particular k=n-perrank([A A])=1 exactly. There is no k>=2 stratum of a minimum-order counterexample. This elementary observation was overlooked in the preceding research strategy. It makes the d=2,k>=3 and d=2,k=2 minimum-order branches in KAHN-ANNIHILATOR-D2-EXPANSION-20261217.md (blob 36340415aae6711232897893ab27bd0274ddcf51) vacuous. In particular n=8,r=6 is already impossible by minimality, without the classification of the two residual structures. The previous lower bounds for a MINIMUM-ORDER counterexample are weaker than this exact identity. They must not be described as additional progress toward excluding such a counterexample. The general annihilator formula and universal doubled-rank bound for arbitrary matrices in KAHN-ANNIHILATOR-COMPOUNDS-MIXED-20261217.md (blob 96c9a4c7bd196e6ac9367993b52c85e2efb92088) are separate statements; this observation does not invalidate their algebraic proofs.

If f is a product of r<=n-2 independent forms, its linear annihilator in R_m is contained in the span of its factors: any annihilator outside their span would give a vanishing product of r+1<n independent forms. The actual remaining problem is r=n-1, where a nonzero product f is annihilated by a linear form outside its span. For an arbitrary, not necessarily minimal, counterexample, do not assert k=1; the above is a minimum-order argument.

We do not independently certify the earlier order-seven paper chain in this note. All new results below, except the explicitly named use of the earlier pair theorem, are proved independently of fixed-order claims.

## 2. Sources and notation

Original problem: https://www.openproblemgarden.org/op/the_permanent_conjecture .
Official arbitrary-order target, checked 2026-12-17: https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2 . It still requests a proof of arbitrary independent linear forms over algebraically closed fields with column supports zero or >=4. The parent reduction is Lean-checked, not this step.
Wilson, R. M., A Diagonal Form for the Incidence Matrices of t-Subsets vs. k-Subsets, European J. Combin. 11 (1990), 609-615, Theorems 1-2, https://www.sciencedirect.com/science/article/pii/S0195669813800467/pdf#page=1 .
Previous general pair theorem and power-kernel result: KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md (blob b044f3e72b28e796707161b39a0579711e793de0).
The characteristic-zero Saxton-Yu proof claim dated 14 December 2026, https://itsdavis.com/solved-conjectures/results/saxton-yu/proof/ , was read. It asserts no positive-characteristic result, and its de Rham contraction divides by positive integers. It is not used below. The work is not Lean-formalized or independently refereed according to the source. Literature search was limited; priority is not certified.

Throughout the new lemmas assume char F !=2,3. Let L and M_1,...,M_(n-1) form a basis of n linear forms, Q=prod M_i, and assume LQ=0 in R_n, Q!=0 in R_n. The latter holds automatically in a minimum-order counterexample. Let v be the vector dual to L: L(v)=1 and M_i(v)=0. Thus v is the corresponding column of the inverse row matrix A^-1. T=supp(v), t=|T|. Separate the variables into X on T and Y on its complement. By rescaling the active variables, assume v=(1,...,1) on X and zero on Y. Let W be the (t-1)-dimensional local linear space of forms annihilating (1,...,1), spanned by x_i-x_t. Put R_T=F[X]/(x_i^3), R_out=F[Y]/(y_i^3). Let T_d be the image in (R_T)_d of the degree-d ordinary polynomials in W. This is a vector subspace, not the kernel of a derivation of the cube ring. Define L_T and C to be the local and outside parts of L. L_T(v)=1.

## 3. Exact local quotient-kernel lemma in degrees 0 through 3

For every t>=1 and every local linear form A with A(1,...,1)=1, define

    K_d={g in T_d: A g in T_(d+1)}.

Then

    K_0=K_1=K_2=0,
    K_3=span_F{ (x_i-x_j)^3 mod (x_a^3) : 1<=i<j<=t }.       (1)

In particular dim K_3=binom(t,2). This is valid in char0 and every char p>=5, with no field-extension assumptions.

Proof. For g in K_d choose ordinary polynomial representatives g0 in Sym^d(W) and h in Sym^(d+1)(W) for g and Ag. Let D=sum_i partial_i. Both Dg0 and Dh are zero, and D A=1. Set F0=A g0-h. It belongs to the ordinary cube ideal, and D F0=g0, D^2 F0=0.

For d<=1 the cube ideal has no terms of degree d+1, so F0=0 and g0=0. For d=2, F0=sum_i c_i x_i^3, so D^2F0=6 sum_i c_i x_i=0, hence F0=0 and g0=0.

For d=3 write uniquely F0=sum_(i,j) h_ij x_i^3 x_j. The coefficients of D^2F0 at x_i x_j for i!=j and x_i^2 give respectively
    h_ij+h_ji=0,
    2h_ii+sum_(j!=i)h_ij=0.
Consequently, by differentiating and using the displayed relations,
    D F0 = -sum_(i<j) h_ij (x_i-x_j)^3.
This proves one inclusion in (1). Conversely, for any skew off-diagonal h_ij choose the diagonal entries by the second relation. The resulting F0 in the cube ideal has D^2F0=0 and g0=D F0 equal to the indicated linear combination of pair-difference cubes. It is an ordinary polynomial in W. The polynomial h=A g0-F0 satisfies D h=0 and has degree 4. Since 1,2,3,4 are invertible in F, a degree-four polynomial killed by D is independent of the coordinate A in the basis (A,W), hence belongs to Sym^4(W). Thus Ag0 and h have the same class in R_T, proving the reverse inclusion. The bounded residues of the pair cubes are -3 x_i^2 x_j+3x_i x_j^2, with distinct pair supports, so are independent. QED.

## 4. Consequences for arbitrary order

Theorem A. Under Section 2, every nonzero bounded monomial of Q has T-degree at least 3. Its T-degree-three component lies in K_3 tensor R_out.

Proof. Each M_i has local part in W since M_i(v)=0. Expanding the ordinary product Q and reducing cubes, the homogeneous local components Q_d lie in T_d tensor R_out. The local degree d+1 equation of LQ=0 is
    L_T Q_d + C Q_(d+1)=0.
Project the local factor to (R_T)_(d+1)/T_(d+1). It follows coefficientwise in the outside monomial basis that Q_d lies in K_d tensor R_out. Apply (1). No derivative on the cube quotient and no cancellation of zero divisors is used.

Theorem B. Write s=|supp(C)|=|supp(L) minus supp(v)|. In characteristic p>=5,
    min(s,p-1) <= n-4,
and in characteristic zero s<=n-4.
Indeed take the smallest local degree d of a nonzero Q_d. Then d>=3 and C Q_d=0. Each outside coefficient has degree b=n-1-d<=n-4. Multiplication by C on degree b is injective when b<s and (char0 or p>b+1). To see this, normalize its active coordinates and embed the cube ring on s variables in the Boolean square-zero ring on 2s variables by x_i -> z_i+w_i. The images of bounded monomials are independent because 2 is invertible. Multiplication by the sum in Boolean degrees a to a+1 has Wilson diagonal factors a+1-i (i=0,...,a), since a<s. These are nonzero when p>a+1. Variables outside C's support are handled by separate bounded monomial coefficients, decreasing the inside degree. Thus the nonzero outside coefficient annihilated by C must have b>=min(s,p-1), or b>=s in characteristic zero. This gives the result.

In particular, in char0 or p>=n-2, a dual vector with support three is forbidden if the corresponding row is nonzero on every coordinate outside those three. This applies to a dense row, or a row missing only a coordinate inside the dual support, or any support configuration with that property. It is an arbitrary-order row/inverse-support obstruction. It does not eliminate general dual vectors of support >=4.

## 5. Exact boundary n=p+3 with dual support three and full outside support

Assume char p>=5, n=p+3, t=3, and C fully supported on the p outside variables. Under Section 2,

    Q = L^(p-1) g,                                             (2)
    g = a_12(x_1-x_2)^3 + a_13(x_1-x_3)^3 + a_23(x_2-x_3)^3
        in R_T, g!=0.

If A is a minimum-order counterexample, all three a_ij are nonzero.

Proof. The leading local degree d is at least 3. If d>=4, the outside coefficient degree b<=p-2 and b<p, so C acts injectively by Wilson as above, contradiction. Therefore d=3. At outside degree p-1, the kernel of C is exactly the span of C^(p-1): in the Boolean embedding the Wilson diagonal factors p-i vanish only at i=0 with multiplicity one, while C^(p-1) is nonzero (choose p-1 distinct active variables) and C^p=0 by Frobenius. Thus Q_3=C^(p-1)g with g in K_3 nonzero. For j=1,2,3, the equation C Q_(3+j)=-L_T Q_(2+j) determines Q_(3+j) uniquely because C is injective on outside degrees p-1-j. The solution is
    Q_(3+j)=(-1)^j C^(p-1-j) L_T^j g.
Higher local degrees vanish in the three-variable cube ring. Since binom(p-1,j)=(-1)^j in F, summing these components gives (2). If a complementary-pair coefficient a_ij is zero, set the remaining local variable x_k to zero. Every pair cube involving x_k becomes a pure cube, and the third term is zero by assumption. Then Q restricts to zero. But the linear specialization is injective on the span of the M_i: its kernel F x_k does not meet their hyperplane because v_k!=0. Therefore it gives an independent product of n-1 forms, contrary to minimum-order minimality. This proves the nonzero coefficient assertion.

Further reduction: for each companion row M, let M_out be its outside restriction. Since M divides the ordinary product Q and M^p=0 in R_n, Q M^(p-1)=0. Its local degree-three component is
    g tensor C^(p-1) M_out^(p-1).
Thus C^(p-1) M_out^(p-1)=0. Applying the prior general odd-prime pair criterion with exactly p outside variables (KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md, Theorem A) gives a scalar a such that
    |supp(M_out-a C)| <= (p-3)/2.
In the important p=5,n=8 case, every companion outside restriction is a multiple of C plus a single coordinate form (possibly zero). The local restriction lies in W. This is an exact necessary structure, not a contradiction for this boundary. The hypotheses t=3 and full outside support are essential to the stated reduction.

## 6. A separate near-dense row result (any order, n<=p+2)

Suppose L misses exactly one variable y, and is fully supported on the other n-1 variables. Then for char0 or p>=n-2, Q is independent of y AS AN ELEMENT OF THE CUBE RING. This is not a claim about the ordinary polynomial Q.

Proof: Q=Q_0+y Q_1+y^2 Q_2 in R_n. Multiplication by L annihilates each coefficient separately, on inside degrees n-1,n-2,n-3. If char0 or p>n-1, Wilson injectivity gives Q_1=Q_2=0. For p=n-1, Wilson gives Q_1=c L^(p-1), Q_2=0 (same one-dimensional kernel argument as Section 5). D_v Q=0 as an ordinary polynomial; ordinary derivatives send the cube ideal to the square ideal. Choose an ordinary representative Q_0(y-independent)+c y L^(p-1) for Q. In the square-zero algebra, compare coefficient y of its directional derivative: (p-1)c L^(p-2)=0, and L^(p-2)!=0 there, so c=0.

For p=n-2, the power-kernel formula from the earlier general-prime note gives Q_1=L^(p-1)N with N linear and Q_2=c L^(p-1). The formula follows by Wilson's Boolean ranks and Frobenius, as proved there. Differentiate the representative along v and compare the coefficient of y modulo the square ideal:
    L^(p-2)(-N+L(D_v N+2v_y c))=0.
Here the square-zero algebra on the n-1=p+1 inside variables has injective multiplication by L^(p-2) from degree1 to p-1: Wilson's two diagonal factors are p-1 and 1, and (p-2)! is invertible. Thus N is proportional to L; applying D_v to the linear equality yields 2v_y c=0. Consequently Q_1=0 in the cube algebra. If v_y!=0 then c=0. If v_y=0, the ordinary coefficient of y^2 in Q is separately killed by D_v (no y-derivative). Differentiate its congruence to c L^(p-1) modulo the inside square ideal, obtaining (p-1)c L^(p-2)=0 and hence c=0. This proves the result.

The conclusion is an extension of the previous order-seven near-dense reduction to arbitrary n<=p+2, not proof of the entire near-dense case. For n=p+3 the same method gives Q_1=L^(p-1)D, with D diagonal quadratic, Q_2=L^(p-1)N, with N linear, and 2d_j v_j+2v_y N_j independent of the inside index j. Indeed before diagonalization write Q_1=L^(p-1)H, H quadratic, and compare the y coefficient of D_v Q in the square-zero algebra: L^(p-2)(-H+L(D_vH+2v_yN))=0. Wilson on degree2 to degree p in p+2 variables gives nullity one, spanned by L^2. Hence H mod the square ideal is in L times degree1. Subtract that ordinary multiple of L from H (its contribution to Q_1 is zero by L^p=0), leaving diagonal D. Applying the same relation and Wilson on L^(p-1) from degree1 to p in p+2 variables, with kernel span L, gives the stated constant coefficient relation. No exclusion of the resulting diagonal case is claimed.

## 7. Additional coefficient-vector criterion (arbitrary order)

In a counterexample P=prod_i L_i in the ordinary cube ideal. For every bounded exponent e of degree n-1, let q_e be the column of coefficients [x^e] Q_i where Q_i=prod_(k!=i) L_k, and T_e={j:e_j=2}. The ordinary gradient relation grad P=A^T(Q_i) shows
    (A^T q_e)_j = 0 if j not in T_e,
    (A^T q_e)_j = 3 [x^(e+unit_j)] P if j in T_e.
For j outside T_e, the exponent e+unit_j is bounded, hence its coefficient is zero. Let s_i=supp(L_i) and J_e be the row indices for which sum_(j in s_i) e_j >= min(|s_i|,p-1) (replace the minimum by |s_i| in char0). The Wilson multiplication injectivity on the supported variables and decomposition by outside monomials imply q_e is supported in J_e: if the local degree is smaller than the bound the relevant component of Q_i must be zero since L_i Q_i=0. Hence
    A[J_e,T_e^c]^T (q_e restricted to J_e)=0.
If this submatrix has full row rank for every bounded e of degree n-1, all Q_i vanish, which is impossible in a minimum-order counterexample. More strongly, in a minimum-order counterexample, for each i there is an exponent e with q_{e,i}!=0, so row i must participate with nonzero coefficient in one such dependency. When char0 or p>=n, J_e can be written purely in terms of the zero set Z_e={j:e_j=0} and T_e, since |Z_e|=|T_e|+1:
    J_e={i: |s_i intersect T_e| >= |s_i intersect Z_e|}.
This is a general checkable necessary condition. It does not claim that all matrices satisfying the condition are counterexamples.

## 8. A concrete failed strengthening

Do NOT attempt to prove that every product of a full independent basis has zero linear annihilator in its cube algebra. This is false, even in characteristic 7. In F7[x,y,z]/(x^3,y^3,z^3), use the independent forms
    y-z, x+2y+2z, x+4y+4z.
Their coefficient matrix has determinant -4=3 mod7. Their nonzero product is congruent to
    (x-y)(x-z)(y-z)
(the ordinary difference is y^3-z^3). Multiplication by x+y+z is zero modulo the cubes, by the elementary alternating identity. This is NOT a Kahn counterexample: the extra annihilator is in the span of the three forms in three variables. It explains why the k=1 problem must use the annihilator outside the span, and why a naive middle-degree injectivity extension fails.

## 9. Actual regression and limitations

Executed check_kahn_local_dual.py locally in this turn with integer modular arithmetic. It computes the dimensions of the actual local quotient kernels in Section 3 for t=1,...,6, p=5,7,11, d=0,...,3, verifies spanning by pair cubes in degree 3, checks the reconstruction identity in Section 5 for seeded coefficient choices p=5,7, and verifies the explicit F7 example.

Actual stdout:
    local quotient kernels 72 PASS
    p+3 boundary reconstruction 16 PASS
    independent basis with nonzero annihilator, F7 PASS

SHA256:
    dd3d6b7d1662db405828cfe5944e6ec9e5969751fc8e96551fcf2f4ba73f4999  check_kahn_local_dual.py
    e01e89e3846c0ed3baaae744845a8d37bffd83c4b540f154b9029710faaf6948  check_kahn_local_dual.log

These are 89 supplemental cases; the paper proofs do not depend on extrapolation. The boundary reconstruction test verifies the claimed form satisfies the algebraic identity, not that a split independent product with that form exists or is impossible.

The unrestricted conjecture remains unresolved. The remaining order-eight minimum-counterexample stratum is r=7, not r=6. The new local criterion does not solve t>=4 or small-characteristic cases in general. No full independent audit of previous fixed-order proofs, Lean check, upstream submission, or historical novelty certification has been performed. The next target should be the actual k=1 case, in particular the p=5,n=8,t=3 boundary sparse outside structure, or a stronger local quotient-kernel theorem in degrees >=4. The vacuous k>=2 minimum-order branches should not be pursued further.
