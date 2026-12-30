# Shared physical nodal curve: exact curve-only tangent rank including every occupied source and target

This is a stronger result than the preceding actual empty HH/LL transfer with omissions. Using the true dual conormal equations of the curve-only tangent subspaces, every occupied HH source relation and occupied LL target is handled uniformly by its legitimate Hermite multiplicity. The resulting global product-Cauchy coefficient has NO omissions. It proves exact expected rank for the actual curve-only tangent family under the displayed coordinate degree and graph gates. The w−1 transverse physical W tangent directions beyond this curve remain to be used to reach AOP's true expected dimension.

## 1. Actual curve, equations, graph

Use the pure nodal polynomial parametrization v(z) of AOP-Certificate-SharedNodalPureCurve-HermiteIntermediates-ActualGlobalEmptyTransfer.md §1: after a fixed invertible ambient W coordinate change, the coordinate polynomials span

    H_M(κ)=span(z,z²,…,z^(M−1),z^M+κ),  κ≠0, γ=(−1)^M κ.

The physical curve is pure in every W factor; its genuine curve derivative v'(z) lies in the actual W tangent. At nonzero parameter v and v' are independent. For each actual point with W label v(τ), A label a, B label b, use only v and v' in the W direction, keeping every true A and B direction. This 'curve-only' affine tangent has dimension a_dim+b_dim. The exact dual equations for a matrix F(z) of H_M entries are

    F(τ) b=0,
    a^T F(τ)=0,
    a^T F'(τ) b=0.

These describe the annihilator of those actual subspaces. There is one redundant radial condition among the first two lists at each point, which causes no problem as we work with the full equivalent system. All rank statements are over C and the actual point parameters.

Take a simple connected bipartite mark graph on a rows and b cols with r edges. Row degrees p or p+1, col degrees q or q+1, p,q≥1,p+q=M−1. Let h,l count high/low rows, k,m high/low cols, all assumed positive for the nontrivial transfer. At coordinate baseline set each actual owner point at its edge (i,j) with independent genuine common curve label v(τ_e), all τ_e≠0 distinct. Write row/col root polynomials P_i,Q_j and their products H_i,K_j. Choose one designated mark x_i in every high row (root s_i) and one y_j in every high col (root t_j), all these edges distinct by the Hall argument of the preceding source. Only x_i receives an A motion from its high row toward all low rows, coefficients X_ui; only y_j receives a B motion from its high col toward all low cols, coefficients Y_vj. Both motions have a common small parameter ε. No mark is selected twice. All W labels stay fixed. The physical equations above are polynomial in ε.

At coordinate baseline the scalar entry F_ij vanishes on every root of P_i and Q_j; if the cell has an owner, it also vanishes to second order at their shared owner's root by the genuine curve derivative. Thus exactly P_i Q_j divides F_ij, roots counted with their true multiplicities. For LL the degree is M−1, so the annihilator is one-dimensional for EVERY cell, including an occupied LL:

    F_uv^(0)(z) = c_uv E_u(z) D_v(z) (z−cd),

where E_u=P_u,D_v=Q_v, and cd=γ/(H_u K_v). For LH/HL the degree is M and the nodal condition makes its baseline annihilator zero whenever H_i K_j≠γ. For HH the degree is M+1 and its annihilator zero in every case. Thus the entire baseline conormal space is exactly lm-dimensional, with independent coefficients c_uv. This argument retains actual derivative multiplicities, including at every owner. In particular unlike the previous full-W baseline it does not prematurely kill occupied LL entries with unused transverse W directions.

## 2. First-order lift of every baseline LL coefficient

Put A_i=P_i/(z−s_i), B_j=Q_j/(z−t_j). For a particular cell of the four sectors use scalar notation

    a0=s_i/H_i, b0=γ t_j/K_j, c0=1/H_u, d0=γ/K_v.

The extra nodal roots for the four root products AB,AD,EB,ED are exactly a0 b0,a0 d0,c0 b0,c0 d0. We write them ab,ad,cb,cd below to avoid confusing their indices with vector-axis widths. This convention is literal products of these scalar parameters.

Let F=F^(0)+ε F^(1)+… solve the true curve-only annihilator equations to first order. In the high-row/low-col cell (i,v), all row roots except s_i and all col roots must still vanish; the derivative equation at an intermediate owner is also retained unless the selected x_i is itself that owner. Thus F_iv^(1) is proportional to ψ=A_i D_v(z)(z−ad). The selected high-row owner's B-arm equation gives the value at s_i (or its derivative when x_i is the owner of this cell):

    F_iv^(1)(s_i) = −Σ_u X_ui F_uv^(0)(s_i)

in the ordinary case. In the occupied-selected case the other arm forces the value zero, and the actual moved curve derivative condition gives the analogous equality for derivatives. Since the common factor D_v includes s_i exactly in this occupied-selected case, it cancels in either value or derivative ratio. Therefore the uniform exact solution is

    F_iv^(1)(z)=
      −Σ_u X_ui c_uv [ E_u(s_i)(s_i−cd)/(A_i(s_i)(s_i−ad)) ]
              A_i(z)D_v(z)(z−ad).                           (3)

If an intermediate owner is not the selected x_i, repeated root in A_i D_v supplies its unchanged derivative condition. The remaining denominator is nonzero under literal intermediate H_i K_v≠γ and distinct labels, as in the previous source.

Similarly the low-row/high-col first-order solution is

    F_uj^(1)(z)=
      −Σ_v Y_vj c_uv [ D_v(t_j)(t_j−cd)/(B_j(t_j)(t_j−cb)) ]
              E_u(z)B_j(z)(z−cb).                           (4)

Here the same cancellation of E_u at selected occupied owner uses its actual derivative condition. All HH first-order entries are zero, because their perturbation right-hand sides from the other sectors vanish at order0; all LL first-order entries can be set zero (or left as free baseline conormal directions). Thus EVERY baseline coefficient tuple c has a true first-order lift. No generic-rank transversality assumption is made.

## 3. Second-order compatibility in ALL HH cells, including an occupied selected owner

At HH(i,j), F_ij^(2) must vanish on A_i B_j roots, with multiplicities. If the HH cell is occupied by an edge e neither x_i nor y_j, the root is repeated in A_i B_j and its unchanged derivative condition is exactly that multiplicity. If e=x_i, its parameter s_i remains as a root of B_j from the col arm and the value F_ij^(2)(s_i)=0 is required. Its moved actual derivative condition supplies the derivative datum there; similarly if e=y_j. Since designated edges are distinct, e cannot be both. Thus in all cases F_ij^(2) must be a scalar multiple of

    φ(z)=A_i(z) B_j(z)(z−ab).

The selected x_i row condition at second order gives RHS −Σ_u X_ui F_uj^(1)(s_i), or its derivative if x_i is the occupied HH owner. The selected y_j col condition gives −Σ_v Y_vj F_iv^(1)(t_j), or derivative in its occupied HH case. In the derivative case the common factor B_j(s_i)=0 or A_i(t_j)=0 cancels exactly against the corresponding derivative of φ; no term involving a non-genuine second W derivative is used. Nonzero denominators follow from generic distinct roots and ab≠s_i,t_j. These inequalities are nontrivial monomial conditions on the free actual edge labels; e.g. ab=s_i implies product H_i K_j=γ t_j. They define nonempty opens.

Using (3),(4), the two required scalar coefficients of φ are therefore

    Q_s =
      Σ_(u,v) X_ui Y_vj c_uv
       [ E_u(s_i)D_v(t_j)/(A_i(s_i)B_j(t_j)) ]
       [ (t_j−cd)(s_i−cb)/((t_j−cb)(s_i−ab)) ],

    Q_t =
      Σ_(u,v) X_ui Y_vj c_uv
       [ E_u(s_i)D_v(t_j)/(A_i(s_i)B_j(t_j)) ]
       [ (s_i−cd)(t_j−ad)/((s_i−ad)(t_j−ab)) ].

These equations are exact for every cell, even where source HH or target LL contains an owner, as their repeated roots were included and derivative data used. If first-order LL entries were chosen differently, these RHS do not change: only the unique first-order LH or HL entries appear. No direct mixed variation of an owner occurs because each designated edge has only one of A/B motion. Each physical derivative equation is linear in that owner's chosen motion.

The necessary second-order condition is Q_t−Q_s=0 in each HH cell. Multiply by nonzero source scalar A_i(s_i)B_j(t_j)(s_i−ab)(t_j−ab), yielding exactly the F difference of the previous nodal Schur formula. Its simplification gives

    Σ_(u,v) X_ui Y_vj c_uv
      E_u(s_i)D_v(t_j)(a−c)(b−d)(s_i−t_j)
      [1/(1−γ/(H_u K_j))+1/(1−γ/(H_i K_v))−1] = 0.       (5)

Here E_u(s_i),D_v(t_j) nonzero since high and low row (resp. col) mark sets are disjoint, and s_i−t_j nonzero since chosen edges distinct. The differences a−c, b−d are nontrivial monomial nonvanishing conditions as before. Absorb all row-pair and col-pair factors by the independent physical X,Y scalar motion choices. The remaining bracket is exact shared vertex-product Cauchy, now as a FULL hk by lm compatibility matrix. Crucially there are NO missing HH source or LL target indices in (5), even if they contain actual owners.

## 4. Exact rank of the actual compatibility matrix

Use the prior product assignment proof: connected graph edge-to-vertex product map is surjective with only total equality; choose constant high-row H*, low-col K* and low-row/high-col roots-of-unity products with U V=γ/λ, solve one nonzero power equation for U, to make the bracket exactly constant+Fourier-geometric Cauchy. Choose its scalar motion matrices X,Y as in the independently proved product-Cauchy Fourier torus max-rank theorem. This witnesses rank min(hk,lm) for the full virtual compatibility matrix. Pull the nonempty rank-open back through the actual graph product map, then intersect with the nonempty opens for distinct edge labels, nonzero denominators and all absorbing factors; irreducibility of the full physical edge-label parameter space ensures actual common choices. No fixed-product distinctness assumption is made. The easy both-tall/both-wide cases and transposing physical A/B in the opposite orientation are as in the previous source. Thus the full actual matrix (5) has rank min(hk,lm).

To pass from this second-order necessary condition to genuine finite ε rank, one may use ordinary analytic Schur elimination of the coordinate baseline: choose a nonzero baseline rank pivot minor of the true full dual equation system, solve those pivot equations for the complementary variables with the lm baseline conormal coordinates as free variables. The resulting residual equation matrix is analytic near ε=0, since the pivot determinant remains nonzero. Its constant coefficient is zero on baseline conormal coordinates. Its first-order coefficient is zero on every such coordinate, because §2 explicitly gave a full first-order lift of every tuple. Any first-order lift differs by a baseline conormal vector, whose first-order residual is also zero. If the order2 residual vanishes at a tuple, an analytic formal lift to order2 satisfying all physical equations exists (solve the pivot equations and impose zero residual coefficients), hence (5) must vanish at that tuple by §3. Thus the second-order residual matrix has rank at least rank(5). This necessary-condition reasoning does not need any unproved sufficiency of higher orders. A nonzero rank-minor of its order2 coefficient implies a corresponding nonzero minor of the actual analytic residual matrix at some sufficiently small nonzero finite ε. All actual moved point labels then remain genuine physical vectors and the W curve and its derivative are genuine.

Consequently the actual curve-only codim is at most lm−min(hk,lm)=max(0,lm−hk). Exact arithmetic gives

    lm−hk = Mab−r(a+b).

The curve-only tangent column count gives the reverse unavoidable codim lower bound max(0,Mab−r(a+b)). Therefore generic actual curve-only rank is EXACTLY min(Mab,r(a+b)) under these graph/degree gates. This is an unconditioned mathematical rank statement about the restricted curve-only actual tangents, not full W tangent AOP at its different expected rank.

## 5. Existence of the connected mark graph under a literal arithmetic gate

For specified a,b,r, define p=floor(r/a),q=floor(r/b), h=r−pa,k=r−qb,l=a−h,m=b−k. Suppose p,q≥1, p+q=M−1, all needed degree maxima ≤opposite vertex count, and r≥a+b−1. A simple bipartite graph with these near-uniform row and col degree counts exists and can be made connected. Indeed enumerate rows with the desired p/p+1 lengths; assign each row consecutively to column residues mod b starting at the cumulative preceding lengths. No repeated col in a row since its degree≤b. Across the entire sequence length r, each col occurs floor(r/b) or ceil(r/b) times, giving exactly the desired k (relabel cols if needed). Every vertex has positive degree.

If this graph has c>1 components, its total cyclomatic excess is r−(a+b)+c≥c−1≥1, so some component contains a cycle edge. Choose a non-bridge edge in that component and an arbitrary edge in a different component. Exchange their cross endpoints (the usual bipartite two-switch). The new cross edges were absent because the components were disjoint. Row/col degrees and simplicity are preserved. Removing the non-bridge edge keeps the first component connected; if removing the other edge splits its component in two, both parts are joined to the first by the two cross edges. Thus the two components merge. Iterate until connected; total edges stay fixed and the same cyclomatic count ensures an available cycle at every nonfinal step. This proves the graph gate without an external graph existence theorem. If r<a+b−1 we have not removed the disconnected component product constraints in the rank argument and no connected graph can exist; do not claim that case.

## 6. Remaining transverse physical directions (not inferred)

For the true Segre W core, let C=w−1. Its true tangent dimension is a+b+C. The present theorem proves expected rank using only the radial and actual one curve derivative among W directions, thereby recovering the full r(a+b)-dimensional curve-only part when it is subabundant. At a true physical critical rank r with Δ=Mab−r(a+b+C), the remaining curve-only conormal codimension is rC+Δ (when nonnegative), while the r actual owners supply exactly rC additional transverse W tangent directions. It is necessary to show their projected dual evaluations on this curve-only conormal have the expected combined rank min(rC,rC+Δ). This is an actual shared-label joint condition, not a consequence of local genericity or of product-Cauchy rank already proved. In particular an owner LL transverse derivative can kill its local curve-only conormal coordinate at the coordinate baseline, but many other owner sectors require transported equations and their global rank is not automated by the present proof.

This isolates the precise remaining genuine full-W mathematical obligation. No arbitrary AOP complete theorem, no Lean result, no finite numerical scans.