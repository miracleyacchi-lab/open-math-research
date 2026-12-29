# Uniform perfect-gap theorem for arbitrarily many binary factors and two large axes

30 Dec 2026 JST, characteristic zero mathematical proof. Let k≥1 and n≥1. The Segre
    (P¹)^k × P^{n−1} × P^{n+k−2}
has every secant of expected dimension. In vector dimensions the two large axes have sizes n and n+k−1. Omit P^0 factors if n=1. For k=3 this generalizes the five-factor δ=2 family to arbitrary k and replaces its finite seeds entirely. No bibliographic-priority, full AOP, or Lean claim.

## 1. Binary parity geometry of the actual corner

Let W=(C²)^⊗k, q=2^{k−1}, so dim W=2q. Use its standard product basis E_v indexed by binary words v∈{0,1}^k. The affine tangent of the pure cone at w_v=E_v is exactly the span of E_v and E_{v⊕e_j} for j=1,...,k, where ⊕e_j flips bit j; call it T_v, dimension k+1. Use as corner owners the q even-parity words. Their radial span U has dimension q and their tangents sum to W, since every odd word is adjacent to exactly k even owners. With π:W→W/U=Q, each T_v∩U is its radial line and V_v=π(T_v) has basis the k odd neighbors of v. Let K_0=ker(⊕_{even v}T_v → W), dim q(k−1). Projection componentwise identifies K_0 with
    K_V={ (z_v∈V_v)_v : Σ_v z_v=0 }.
Indeed the projection is injective by independence of the q radial coordinates, and the target has dimension kq−q=q(k−1) by the sum of V_v spanning Q.

Choose distinct scalars t_v indexed by even words, e.g. distinct integers. Put β_v=(t_v,t_v²,...,t_v^{k−1})∈C^{k−1} (zero-dimensional if k=1). Then the linear map
    L:K_V→ Q⊗C^{k−1}, z↦Σ_v z_v⊗β_v
is an isomorphism. For each odd word u, the only nonzero scalar coefficients (z_v)_u may belong to its k distinct adjacent even owners. Their sum is zero, and if L also vanishes, the k Vandermonde equations with degrees 0,1,...,k−1 force all k coefficients zero. All odd coordinates thus vanish. Dimensions agree. This is an exact coordinate proof on actual pure-point tangents, not arbitrary generic normal spaces.

## 2. Perfect-rank arithmetic and base case

Let A_n=C^n, B_n=C^{n+k−1}. Ambient dimension N_n=2q n(n+k−1), single nonzero affine tangent dimension D_n=1+k+(n−1)+(n+k−2)=2(n+k−1). Thus the expected perfect rank is r_n=q n precisely, with no rounding.

For n=1, the actual rank-q marks in W⊗C^k are w_v⊗(1,t_v,...,t_v^{k−1}), v even. At each even W coordinate, the last-factor arm gives its whole C^k. At each odd W coordinate, the k neighboring owners supply exactly the k independent last vectors by the same Vandermonde. Therefore their genuine affine tangent sum is the entire ambient space, and the sum of dimensions equals it. This includes k=1 trivially.

## 3. Actual induction n→n+1

Decompose A=A_n⊕C a_+, B=B_n⊕C b_+. The ambient W⊗A⊗B is the direct sum of the old interior W⊗A_n⊗B_n, the two edges W⊗A_n⊗C b_+ and W⊗C a_+⊗B_n, and the corner W⊗C a_+⊗C b_+. Take an old list of r=q n actual pure marks w'_j⊗a_j⊗b_j in the interior, with full old tangent sum by induction. On expanding to enlarged dimensions their tangent columns give the old interior tangents and separate edge spaces P_A=span(w'_j⊗a_j), P_B=span(w'_j⊗b_j), no corner. At ε=0 add q actual corner marks w_v⊗a_+⊗b_+, v even. Their tangent columns give corner T_v and edge spaces U⊗A_n,U⊗B_n. The corner is full, and exact remaining edge quotients identify with
    Q_A=(Q⊗A_n)/span(π(w'_j)⊗a_j),
    Q_B=(Q⊗B_n)/span(π(w'_j)⊗b_j).

The cross-rank condition needed is nonempty on the SAME physical old factor variables as the old full-interior condition. To see this, specialize the old list using every odd coordinate pure basis vector w'_u=E_u, paired with e_j⊗f_j for every j=1,...,n, where e_j are the A_n basis and f_j the first n B_n basis vectors. These are exactly q n actual pure points. Their projected edge spaces are Q⊗A_n and Q⊗span(f_1,...,f_n), so Q_A=0, Q_B=Q⊗span(f_{n+1},...,f_{n+k−1}). As before, this special old witness need not itself satisfy the old interior rank.

Fix y_v=Σ_{j=1}^{k−1} t_v^j f_{n+j} in B_n and move the q corner marks simultaneously, physically:
    w_v⊗a_+⊗(b_++ε y_v).
For each new mark choose a genuine tangent basis consisting of T_v in W tensored with its two last vectors and the A_n/B_n direction arms (these are complementary to the marked large-axis lines for every ε). Keep the old genuine tangent columns embedded. At ε=0, K_0 is literally a subspace of the full tangent column kernel, using only the new T_v corner columns. For a relation (z_v)∈K_0, the derivative of those columns is precisely the Bedge vector Σ_v z_v⊗a_+⊗y_v, after cancellation of the corner contribution Σ_v z_v=0. Modulo the actual base edge span, at the special old witness this derivative becomes L of §1, an isomorphism onto all of Q_B. It has no other required output.

Projected A/B edge ranks r and full rank of (edge spaces + derivative vectors from a fixed K_0 basis) are polynomial nonzero-minor conditions in the unrestricted old physical factor variables (all corner variables fixed). The special witness proves these opens nonempty. The old full-interior rank is another nonempty polynomial open by induction on the SAME irreducible product of nonzero factor vector spaces. Intersect those opens, so one old tuple simultaneously has old full rank and the required true quotient derivative. At ε=0 its tangent sum fills the old interior, Aedge and corner; Bedge codimension is q(n+k−1)−r=q(k−1), precisely the dimension of K_0. The above derivative restricted to K_0 surjects on the entire corresponding coker. By ordinary polynomial perturbation Schur-complement elimination, the invertible initial rank block can be eliminated and the missing block has first coefficient of full rank: some full target determinant has nonzero leading ε coefficient. Therefore a finite nonzero ε achieves full actual tangent rank. The new list has exactly r+q=q(n+1) marks, precisely its perfect critical rank.

This proves full perfect rank for every n by induction. Independence of all tangent summands at this perfect rank gives lower ranks by selecting subsets of marks. Full rank gives higher ranks by adjoining marks. Hence all secant dimensions are expected by the actual tangent criterion. Every proof step is uniform in k; no modular base test or width scan is needed.

## Scope

This establishes a genuine complete-format infinite family for every k. At k=1 it recovers the elementary two-by-n-by-n pencil tangent statement; at k=2 it gives (2,2,n,n+1), not the defective equal-axis (2,2,n,n). At k=3 it gives (2,2,2,n,n+2). The equal-axis and other gaps at k≥4 are not claimed from this proof. To formalize later, only coordinate tangent formulas, parity hypercube neighbors, Vandermonde minors, direct-sum rank, nonzero polynomial opens, and a first-order rank lemma are required.
