# Friedland — all-rank polynomial interpolation and split-bundle reduction

2026-12-02 JST. Descriptive ID BUNDLE-GLOBAL-20261202. General mathematical statements below; exact finite certificates; no Lean verification; original conjecture unresolved. No literature novelty or new independently solved format count is asserted. The reduction is independent of the previous Fourier constructions and has no divisibility condition on r. It uses classical Birkhoff–Grothendieck and basic elementary modifications on the projective line.

## 1. Target, scope, and exact dual space

Let A,B be complex spaces of dimensions a,b>=3; put s=a+b-2, B0=(a-1)(b-1), and take any 1<=r<=B0+1. Write d=ab-r. For general pairs (x_i,y_i), define V={M in A*⊗B*: M(x_i,y_i)=0 for all i} and N_i={M in V: M(x_i,-)=M(-,y_i)=0}. The r pair evaluations are independent: coordinate pairs give a witness. The r-1 remaining evaluations on the (a-1)(b-1)-dimensional space of matrices killing x_i,y_i are independent for general other pairs, again by coordinate witnesses in the quotient spaces. These rank-open conditions can be imposed simultaneously for all i. Thus dim V=d and dim N_i=d-s. The critical target r=ceil(abc/(s+c)), a<=b<=c<=B0, satisfies c<r<=B0+1, by monotonicity of abc/(s+c) in c and the identity s+B0=ab-1.

Fix any distinct finite nodes t_i. For z_i=(1,t_i,...,t_i^(c-1)), the dual of the r-term rank-one sum Jacobian is the space of V-valued polynomials M(t) of degree <=c-1 with M(t_i) in N_i: the z variations require each coefficient to lie in V, and the x,y variations require the two contractions at each node to vanish. Therefore the elementary modification

    0 -> E -> V⊗O -> ⊕_i (V/N_i)_{t_i} -> 0

has rank d and degree -rs. By Birkhoff–Grothendieck, E=⊕ O(-lambda_j), sum lambda_j=rs, 0<=lambda_j<=r (E lies between V⊗O(-r) and V⊗O). The corank of the full Jacobian for the chosen z_i is exactly h0(E(c-1))=sum_j max(0,c-lambda_j). In particular the greatest fully spanned width for this fixed data is min_j lambda_j. For r at the expected critical value, rs>=dc. Thus proving lambda_min>=floor(rs/d) for the relevant nonexceptional formats would suffice for the entire original conjecture; balance (all degrees in floor/ceil of rs/d) would be stronger than necessary. Neither statement is proved in general. The specialization to a rational normal curve is sufficient, not known to be necessary for generic unrestricted z.

For an exact formulation with no specialization whatsoever, assume c<=r. Evaluation at the distinct t_i is an isomorphism from scalar polynomials of degree <=r-1 to C^r. Any full-column-rank r×c third-factor matrix Z is therefore evaluation of a basis of a c-dimensional subspace L of this polynomial space. Its full Jacobian corank is exactly

    dim( H0(E(r-1)) intersect (V⊗L) ),

where both spaces are embedded in V⊗C[t]_{<=r-1}. Conversely every such L realizes a Z. General L gives the unrestricted generic third-factor problem. This is an exact equivalence; the low-degree choice L=C[t]_{<=c-1} is a particular sufficient witness.

## 2. Factorization into two individually balanced bundles: all dimensions

Let E_A=ker(A*⊗O -> ⊕ C_{t_i}) with the ith evaluation x_i, and define E_B similarly by y_i. Put p=floor(r/a), u=r mod a, q=floor(r/b), v=r mod b. For fixed distinct nodes and general factors,

    E_A = O(-p)^(a-u) ⊕ O(-p-1)^u,
    E_B = O(-q)^(b-v) ⊕ O(-q-1)^v.

Proof: distribute the evaluations x_i among coordinate vectors with p or p+1 assignments per coordinate; the kernel is then the displayed direct sum. In general the rank-open conditions h0(E_A(p-1))=0 and h0(E_A(p))=a-u hold (the evaluation map has maximal rank at this coordinate witness, and rank cannot exceed the dimension bound). Splitting and total degree -r imply the displayed degrees: none smaller than p, exactly a-u equal p, the remaining u must all equal p+1. The same proof holds for B. These nonempty open conditions and the pair-rank conditions in section 1 intersect on the irreducible factor parameter space.

There is a short exact sequence of vector bundles, for general pairs and arbitrary distinct nodes,

    0 -> E -> E_A⊗E_B -> ⊕_{i=1}^r O(-2[t_i]) -> 0.      (1)

The ith map is the constant scalar functional M -> M(x_i,y_i), valued in O(-2[t_i]) because each of its two factors vanishes at t_i. To see that the kernel is E, near t_i choose bases with the first scalar coordinate evaluating x_i and y_i; let w=t-t_i. The local matrix entries of E_A⊗E_B have divisibilities w^2 at the corner (1,1), w on the rest of the first row/column, and no restriction elsewhere. Its kernel under all scalar functionals lies in V and kills x_i and y_i at t_i. Conversely a section of E satisfies those row/column divisibilities and its corner scalar is identically zero (since it is V-valued), hence has the required w^2 divisibility. Away from the nodes the condition is simply membership in V. This proves equality of the sheaf kernels. The map is surjective on fibers away from the nodes by independence of the r pair evaluations. At t_i, the ith component reads the rescaled corner (the coefficient after division by w^2). All other r-1 components read only the bottom (a-1)×(b-1) block in the fiber, and these functionals are independent by the quotient-rank condition above. Thus the map is surjective everywhere, and (1) is exact. The degree check is -r(a+b)+2r=-rs, rank ab-r=d.

## 3. An explicit smaller polynomial map, with no rounding losses

Choose column-reduced polynomial bases f_mu of E_A and g_nu of E_B of degrees p_mu∈{p,p+1}, q_nu∈{q,q+1}, respectively. For the affine chart, write

    ell_i,mu(t)=f_mu(t)(x_i)/(t-t_i),
    m_i,nu(t)=g_nu(t)(y_i)/(t-t_i).

These are polynomials (zero when appropriate). At width c, the global-sections map in (1) is

    (C_mu,nu(t)) -> ( sum_mu,nu ell_i,mu(t) m_i,nu(t) C_mu,nu(t) )_i,
    deg C_mu,nu <= c-1-p_mu-q_nu,
    deg output_i <= c-3.

Its kernel is precisely the full Jacobian dual kernel with the prescribed rational-normal-curve z_i. Source dimension is S=sum_mu,nu max(0,c-p_mu-q_nu) and target dimension is T=r max(0,c-2). For ALL ordered critical target formats with c>=8, S=abc-r(a+b) and T=r(c-2), so S-T=dc-rs<=0. Proof: with F=abc/(s+c) and r=ceil F,

    ceil(r/a)+ceil(r/b) <= r(1/a+1/b)+2-1/a-1/b
                         < F(1/a+1/b)+2
                         = c - c(c-2)/(s+c)+2 < c.

The last inequality uses a,b<=c and c(c-2)/(3c-2)>2 for c>=8. Hence every p_mu+q_nu<c, giving the source formula by summation. There is no integrality loss or r=hb constraint. This does NOT imply injectivity: the entries are products of two structured polynomials, not independent arbitrary coefficients. Establishing injectivity for the actual maps at the critical r is the remaining global step. Surjectivity as a sheaf map in (1) is also not injectivity on global sections. This distinction is essential.

## 4. Exact degree algorithm for arbitrary r and simultaneously all widths

The affine polynomial module E consists of P(t)∈V[t] satisfying U_i P(t_i)=0 for matrices U_i with kernel N_i and rank s. Start with the identity polynomial basis of V[t]. At a new distinct t_i, the prior basis evaluates to an invertible matrix (its determinant is a nonzero constant times the product of previously used (t-t_j)^s). Sort columns by degree; use Gaussian elimination on their evaluated U_i-values, scanning least degree first. Subtract pivot columns only from later columns and rescale as needed. This is a unimodular polynomial column operation preserving independence of leading coefficient vectors: subtraction of a smaller degree cannot change the leading term of the larger, and equal-degree additions are elementary operations on leading vectors. At the end, the nonpivot columns evaluate into N_i, while the s pivot columns have independent images modulo N_i. The next module is generated by nonpivots unchanged and each pivot multiplied by (t-t_i). This follows by expressing a section in the previous basis: the pivot coefficients must vanish at t_i. Multiplication increases exactly s column degrees by one and preserves independence of leading vectors. Induction proves the module basis and sum of degrees rs.

For any polynomial combination of the final basis, its degree is the maximum of coefficient degree plus corresponding column degree, since leading coefficient vectors are independent. Hence the number of free scalar coefficients under a degree bound c-1 is exactly sum max(0,c-lambda_j). This supplies a purely algebraic verification of the splitting formula without computing sheaf cohomology. It is an exact finite algorithm for each arbitrary a,b,r, not an all-parameter proof that its degree distribution is balanced. The obstacle is controlling ranks of the evaluated low-degree columns under the actual shared V,N_i; those subspaces are not independent random subspaces.

## 5. Additional global duality and differentiation constraint

Let D=sum[t_i]. The complementary modification E'=ker(V*⊗O -> ⊕ (V*/N_i^perp)_{t_i}) is E*⊗O(-D). Locally this follows from E having local basis with factor w in the s coordinates transverse to N_i; dualizing and multiplying by w produces the complementary w factors. Thus its splitting degrees are r-lambda_j. If the generic degrees at fixed general x,y have alpha=min lambda and beta=max lambda with beta-alpha>=2, take polynomial sections M∈E(alpha), Q∈E'(r-beta) over the rational function field of the distinct nodes. Then Q(t)(M(t))=0 as a polynomial: it vanishes at all r nodes and degree <=r-(beta-alpha)<r. More generally fix Q at the generic node data, differentiate M with respect to any positive number of node variables drawn from a subset I of cardinality <beta-alpha. At every node not in I the differentiated section remains in N_j (V and N_j fixed when the nodes move). Pairing with Q therefore vanishes at r-|I| nodes and has degree at most r-(beta-alpha)<r-|I|. It vanishes identically. This holds for arbitrary orders of differentiation using that subset of nodes. It gives a necessary rigidity identity for unbalanced splitting but does not eliminate all such splitting types. Do not use it to claim general balance.

## 6. Executed verification and honest limits

verify.py: GF(1009), GF(1013), 12 (a,b,r) cases including prime and nonmultiple r; 24 full module bases checked for leading independence, membership and exact degree sum, 20 balanced, 4 unbalanced corresponding to the two known exceptions (3,3,3) and (3,5,5). 48 independent reduced-matrix ranks, factorized polynomial-map ranks, and original untransformed Jacobian ranks checked equal to the formula at floor/ceil of rs/d. All literal widths in these tests have abc<=1000. The unbalanced finite-field results agree with known characteristic-zero exceptions; finite-field deficits alone do not prove characteristic-zero deficits.

scan.py: for every ordered pair 3<=a<=6, a<=b<=8, take every c in [b,(a-1)(b-1)] and group by exact expected r. 132 rank plateaus, 215 critical formats. One exact GF1009 polynomial basis per plateau; all 129 nondefective plateaus balanced, 3 deficient plateaus with precisely one missing width each: (3,3,3),(3,5,5),(3,7,7), also reproduced GF1013. Zero sampling retries in initial scan. Every one of the 212 other formats has a finite witness of full Jacobian rank over C by the integer lifting of the factor vectors and nonzero maximal minor mod p. This is finite verification, not a new proof for infinitely many formats or assertion of literature novelty. Literature covers many of these already. 48 matrix identities and 132 plateau checks are different metrics; do not add as solved-format counts.

References: S. Friedland, On the generic and typical ranks of 3-tensors, LAA 436 (2012), 478–497, arXiv:0805.3777; Abo, Ottaviani, Peterson, Induction for secant varieties of Segre varieties, arXiv:math/0607191, Trans. AMS 361 (2009); FormalConjectures TensorRank.isGenericRank_of_le_critical; Birkhoff–Grothendieck splitting theorem (e.g. https://sites.math.washington.edu/~jarod/moduli.pdf, Thm 9.1.5). No claim that the present factorized sequence is a new result in the entire literature. No proof of arbitrary critical r, no Lean/lake available, no official submission. Shared ledger and README retrieval failed HTTP 429 at start; no confirmed remote update. Future focus must be proving the global injectivity, not increasing finite scan ranges or counting auxiliary restricted families as full progress.
