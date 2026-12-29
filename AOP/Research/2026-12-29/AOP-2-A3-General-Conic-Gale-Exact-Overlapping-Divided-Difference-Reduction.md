# General three-factor AOP conic Gale reduction and exact overlapping-label divided differences

30 December 2026 JST. New exact sufficient linear-algebra reduction for arbitrary three-factor dimensions with first vector dimension 3, not a proof that its final matrix has maximum rank. All points and all row-space constraints below are physical. The previous conic motif and low-gap calculations are not assumed. Characteristic zero.

## 1. Actual tensor conormal at a true pure tuple

Let b,c,r be integers, with b,c <= r, r <= 2b,2c. Put p=r-b, q=r-c, u=r-2p=2b-r, v=r-2q=2c-r. Take full-row-rank A in Mat(b,r), B in Mat(c,r), actual nonzero columns a_i,b_i (i=1,...,r). Let X in Mat(r,p), Y in Mat(r,q) have column spaces ker A, ker B respectively. The notation Xᵀ,Yᵀ uses algebraic transpose, not complex conjugation.

Choose pairwise distinct scalar t_i, any Q_i, and physical first-axis factors w_i=(1,t_i,t_i²+ε Q_i). The tangent at the i-th pure tensor w_i⊗a_i⊗b_i consists of variations in the three actual axes. Let F be an ambient covector, and pull it back to the r×r matrix with entries F_{ij}=F(-,a_i,b_j) in (C³)*. Because A,B have full row rank the pullback is injective, and its image is exactly the three component matrices M satisfying Xᵀ M=0, M Y=0. This follows by the ordinary quotient A:C^r→C^b, B:C^r→C^c, not an arbitrary flattening relaxation.

F annihilates all r genuine tangents iff additionally F_{ii}=0 and every F_{ij} annihilates both w_i and w_j. Indeed the W-arm gives the diagonal condition, the A/B-arms give the respective column/row evaluations against w_i, and the columns a_i,b_i span. For i≠j, w_i,w_j are independent because their second coordinates differ and first coordinates equal1. Their perpendicular line has the following unique generator with third coordinate1:
    (t_i t_j+ε H_{ij}, -(t_i+t_j)-ε C_{ij}, 1),
    C_{ij}=(Q_j-Q_i)/(t_j-t_i),
    H_{ij}=(t_i Q_j-t_j Q_i)/(t_j-t_i)=t_i C_{ij}-Q_i=t_j C_{ij}-Q_j.
The denominator is nonzero. Thus write the covectors as scalar S_{ij} times this vector, with S_{ii}=0. This is an exact bijection between original conormals and scalar-matrix solutions below.

Write D=diag(t_i), Qd=diag(Q_i), use ⊙ for entrywise multiplication. C diagonal entries may be arbitrary (Sdiag=0). The third and second component constraints become
    Xᵀ S=0, S Y=0, Sdiag=0,
    Xᵀ D S+ε Xᵀ(C⊙S)=0,
    S D Y+ε(C⊙S)Y=0.
The first component constraints follow exactly. For the left equation use H⊙S=(C⊙S)D-S Qd (true offdiag, diag irrelevant) to factor (Xᵀ D S+εXᵀ(C⊙S))D-εXᵀ S Qd. For the right use H⊙S=D(C⊙S)-Qd S similarly. Hence there is no lost tangent row. For ε≠0, the last two equations imply the further exact constraint
    L(S):=Xᵀ(C⊙S)Y=0
by right-multiplying the left equation by Y (S Y=0). The right equation gives the same constraint. Adding L=0 to the displayed ε-system changes no solution for ε≠0.

## 2. Sufficient limiting linear rank criterion

Assume [X, D X] and [Y, D Y] respectively have column ranks 2p and 2q, so
    U=ker Xᵀ ∩ ker XᵀD, dim U=u,
    V=ker Yᵀ ∩ ker YᵀD, dim V=v.
At ε=0 the augmented system, which includes L=0 even at zero, has exact solutions in U⊗V with Sdiag=0 and L(S)=0. This is ordinary matrix tensor subspace intersection; no genericity claim beyond the actual displayed ranks.

Define the combined map
    M: U⊗V → C^r ⊕ Mat(p,q), S↦(diag(S), Xᵀ(C⊙S)Y).
If one physical choice X,Y,t,Q as above gives rank M=min(uv,r+pq), then the dimension of this augmented limit kernel is max(0,uv-r-pq). The original linear system at nonzero ε has polynomial coefficients in ε and contains exactly the same solution subspace as the augmented nonzero system. A nonzero minor of the augmented matrix at zero persists for generic nonzero ε, so its kernel dimension is at most this limiting value. By the general tangent dimension count, its kernel dimension is always at least max(0,3bc-r(b+c+1)). These values agree:
    uv-pq-r=(2b-r)(2c-r)-(r-b)(r-c)-r=3bc-r(b+c+1).
Thus the desired expected tangent rank min(3bc,r(b+c+1)) follows from rank M. Actual conormal dimension equals this kernel dimension by §1, and Terracini then gives the expected secant dimension. The claim is only sufficiency: failure of this particular limiting witness need not mean a defect. Known square a3 defects cannot satisfy this criterion at their defective ranks.

If p=0 or q=0, the L target is zero; the argument remains valid with the empty matrix convention. For u=0 or v=0, the limiting kernel is already zero and expected room nonpositive. If r lies outside the stated range use other methods; do not extend these dimensions by negative quantities.

## 3. Actual two-pivot Gale chart with arbitrary shared physical labels

For each a=1,...,p choose two distinct physical labels i_a,j_a, all 2p labels distinct. Let K be their complement (u labels). Set the rows X_{i_a}=X_{j_a}=e_a, and X_{k,a}=x_{k,a} for k∈K arbitrary. Then [X,DX] has full column rank 2p because in its pivot rows it is a block diagonal family of invertible 2×2 matrices [1,t_i;1,t_j]. Take A to be any full-row-rank matrix with kernel span X. Its columns are nonzero: at pivot labels, ker Xᵀ contains e_i-e_j, and at every free label the corresponding unknown in ker Xᵀ can be chosen nonzero with pivot compensation. Evaluating coordinate functionals on ker Xᵀ therefore gives nonzero primal columns. This works even when some x entries vanish.

A basis of U is indexed by k∈K, with coordinate k equal1, other free labels zero, and pivot entries
    U_{i_a,k}=-x_{k,a}(t_{j_a}-t_k)/(t_{j_a}-t_{i_a}),
    U_{j_a,k}=-x_{k,a}(t_k-t_{i_a})/(t_{j_a}-t_{i_a}).
These solve both XᵀU=0 and Xᵀ D U=0 exactly. Construct Y and V similarly, using disjoint pairs h_b,g_b within the Y chart (b index here denotes a column 1,...,q), free labels J of size v, coefficients y_{l,b}. There is **no disjointness assumption between the X and Y label partitions**; they refer to the same r physical points. Primal B has nonzero columns by the same argument. All t denominators within each pivot triple are nonzero because t_i pairwise distinct and its free label distinct from its two pivots.

For a basis tensor U_k⊗V_l of U⊗V, the row(a,b) of L is
    x_{k,a} y_{l,b} P_a(t_k) R_b(t_l)
    · Qpoly[t_{i_a},t_{j_a},t_k,t_{h_b},t_{g_b},t_l],
where P_a(z)=(z-t_{i_a})(z-t_{j_a}), R_b(z)=(z-t_{h_b})(z-t_{g_b}), and brackets denote the fifth divided difference, with repeated nodes allowed. Here Qpoly is any polynomial taking the specified values Q_i at t_i, and choose C_{ii}=Qpoly'(t_i). Diagonal choices of C do not affect rank of the combined map M because changing C_{ii} changes L by a linear combination of diag(S) rows.

Proof: the weights X_{i,a} U_{i,k} are supported at the three actual nodes i_a,j_a,k and equal x_{k,a} times the functional subtracting affine interpolation at the two pivots from evaluation at t_k. This functional equals P_a(t_k) times the second divided difference in t on those three nodes. Likewise for Y,V in s. Since C(t,s)=Qpoly[t,s], applying both second differences gives the fifth difference on the six nodes. To justify repeated nodes precisely, for monomial Qpoly(z)=z^d the first difference is Σ_{h=0}^{d-1} t^h s^{d-1-h}; second difference of z^h is the complete homogeneous polynomial h_{h-2} on its three nodes (zero for h<2). Apply both and convolve their generating functions to obtain h_{d-5} on the multiset of all six nodes (zero d<5). This is the polynomial fifth divided difference, including repeated cross-node labels. By linearity, the stated identity is valid for all polynomials. Intrachart pivot denominators are the only denominators used. Cross-chart overlap is fully retained, not silently separated.

The other r rows of M are the literal diagonal rows (U_k)_i (V_l)_i, i=1,...,r. These must be included in every claimed full minor. There is no guarantee their rank or independence from L merely because p,q,u,v are large.

## 4. Exact rational-pole representation and remaining difficulty

One may instead set Q_i to the values of a rational function analytic at the chosen nodes; take C_{ii}=its derivative. For Q(z)=1/(z-ζ), ζ≠t_i, the divided difference C(t,s)=-1/[(t-ζ)(s-ζ)], valid on the diagonal by derivative as well. Hence its contribution to L is a negative Kronecker product:
    L_{(a,b),(k,l)} = - A(ζ)_{a,k} B(ζ)_{b,l},
    A(ζ)_{a,k}=x_{k,a} P_a(t_k)/[(t_{i_a}-ζ)(t_{j_a}-ζ)(t_k-ζ)],
    B(ζ)_{b,l}=y_{l,b} R_b(t_l)/[(t_{h_b}-ζ)(t_{g_b}-ζ)(t_l-ζ)].
In particular, a sum of simple poles with arbitrary coefficients gives the literal sum of these Kronecker products, same ζ in the two factors, plus the literal unchanged diagonal rows. This is a legal physical Q-values specialization, because arbitrary prescribed Q_i occur in the actual w_i. A polynomial with matching values and derivatives exists by Hermite interpolation, if desired.

The hard strict rectangular critical case has p>u and q<v generically, so a single Kronecker term has rank at most u q; its full row or column rank in EACH factor does not imply rank M. Multiple poles and actual common free coefficients x,y must be coupled, and their overlapped labels affect the diagonal rows. Choosing independent abstract factors for each pole would be invalid. A sparse one-free-label X partition and one-column Y partition reduces L to blockwise scalar divided differences, but diagonal constraints can be concentrated on already saturated blocks. Hence no general rank proof claimed here. Precisely the remaining obligation is a genuine nonzero rank-min(uv,r+pq) minor of M, or a different method if this conic degeneration is insufficient. This is an arbitrary-size, exact physical reduction, not a fixed-gap scan or Lean proof.
