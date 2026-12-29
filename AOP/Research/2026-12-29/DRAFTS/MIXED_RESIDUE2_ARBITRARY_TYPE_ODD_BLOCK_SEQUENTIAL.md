# Arbitrary-type synchronized singular h-tail block for residue-2 mixed square

This strengthens AOP-Symbolic-Mixed-Residue2-Odd-Tail-Block.md: the h-tail block can have **any mixture of all four types A,B,C,D**. There is no residual type-count restriction. It is a symbolic characteristic-zero proof, no finite search, pending independent audit.

## Consequence

For K≥4, h≥3, choose one base axis of vector dimension a≥h+1 and two other axes of dimensions ≥2. Put N=product of all base vector dimensions, S=sum of all base dimensions minus one each, and r=N−S−h. If `S≡2 (mod h)`, then r-th secant of the complete Segre (any positive vector dimension d for the last factor) has expected dimension. Indeed the concentrated core is the full (h+1)×2×2 core with S0=h+2 and r0=2h+2 marks. The residue-2 weighted square on this core is already established, and there are T=S−S0≥0 remaining tail labels, a multiple of h. Partition ALL remaining T labels into arbitrary h-tail blocks. Apply the synchronized singular theorem below successively to each. No heterotypic 2h weighted block is needed. Thus the concentrated mixed-core theorem has no parity or componentwise congruence hypotheses beyond S≡2 mod h, a≥h+1. This is a fixed-rank statement, not all ranks unless combined with appropriate adjacent established layers.

## 1. Charts and the synchronous singular limit

The core parametrization is `p(x,B,C)=x⊗(1,B,C,BC)`, with normalized wide-axis vector x in h+1 coordinates, first coordinate x0=1, second coordinate A, and h−1 distinguished tail coordinates. Let H be the linear hyperplane x_A=0, and e_A the unit vector in the A coordinate. For each new owner i=1,...,h choose a normalized y_i∈H, such that y_1,...,y_h form a basis of H. For ε≠0 let the owners' core parameters be
`x_i=y_i+u_i ε e_A, B_i=v_i ε, C_i=w_i ε`,
where u_i,v_i,w_i are nonzero parameter constants. The four scalar functions are BC,AC,AB,ABC; write k_j=2 or 3 for the total degree of the type of label j. Write σ_j(i) for the product of the constants u_i,v_i,w_i over the scalar support of the type of j. Impose σ_j(i)≠σ_j(j) for every i≠j. Such simultaneous conditions are nonempty, e.g. u_i=v_i=w_i=i for i=1,...,h.

Write a core covector λ as four linear forms λ00,λ10,λ01,λ11 on x-space. Its evaluation is `λ(p(x,B,C))=F(B,C)(x)` with `F(B,C)=λ00+Bλ10+Cλ01+BCλ11`. The conormal conditions on a selected tail owner i are exactly the previous core/tail formula:
- λ annihilates all r0 core marks.
- λ annihilates p at its own core point and the derivative directions tangent to the scalar fiber of its type.
- the coefficient at its own tail column is determined by the full equality d(λp)+ρ_i ds_type(i)=0; at a different tail j it is `ρ_j=λ(p(x_j,B_j,C_j))/(s_type(j)(i)−s_type(j)(j))`.

For the first set of fiber directions, derivatives in all h−1 distinguished wide-axis tail coordinates leave every scalar unchanged. Together with the own value, they imply
`F(B_i,C_i)(y_j)=−u_i ε F(B_i,C_i)(e_A)`
for every normalized y_j∈H: the linear functional vanishes along the differences y_j−y_i, which span no more than those distinguished coordinate directions. The limiting statement at ε=0 is λ00|H=0. For the two remaining fiber directions in the (A,B,C) coordinates, use two independent constant vectors orthogonal to
`n_i=(1_A/u_i, 1_B/v_i, 1_C/w_i)`,
where 1_A,1_B,1_C are the indicators of membership in the support of the scalar of owner i. Indeed the scalar gradient at ε≠0 equals ε^{k_i−1}σ_i(i) n_i, so these constant directions are exactly a basis of its kernel (independent of ε). Their images under dp are regular in ε and at ε=0 give the condition
`(L,p_i,q_i) ∈ span(n_i)`,
where `L=λ00(e_A), p_i=λ10(y_i), q_i=λ01(y_i)`. This is a two-independent-equation condition on the three-vector. Together with λ00|H=0 it gives all limiting owner fiber/value conditions (S0=h+2 linear conditions). The actual dimension h after adding the core marks will be checked explicitly in §3.

## 2. Exact leading-pole formulas

For i≠j, the preceding own-value/fiber identity gives the contribution of F(B_i,C_i) at the x_j of another owner:
`F(B_i,C_i)(x_j)=(u_j−u_i) ε F(B_i,C_i)(e_A)`.
Changing B,C from owner i to owner j adds
`ε[(v_j−v_i)λ10+(w_j−w_i)λ01](x_j)+ε²(v_jw_j−v_iw_i)λ11(x_j)`.
For regular moving conormal bases, dividing λ(p(x_j,B_j,C_j)) by ε and taking the limit therefore gives exactly
`(u_j−u_i)L+(v_j−v_i)p_j+(w_j−w_i)q_j`.
The scalar denominator is precisely `ε^{k_j}[σ_j(i)−σ_j(j)]`. Hence the finite residue after scaling the j target column by ε^{k_j−1} is
`G_ij=((u_j−u_i)L+(v_j−v_i)p_j+(w_j−w_i)q_j)/(σ_j(i)−σ_j(j))`.
The own coefficient uses any coordinate support direction ξ∈{A,B,C} belonging to the type of owner i. From the derivative relation,
`lim ε^{k_i−1}ρ_i = −g_ξ/(σ_i(i) n_{i,ξ})`,
where g=(L,p_i,q_i). This is well-defined and independent of the chosen support direction, by the parallel-normal condition. Since the own support derivative denominator is nonzero after the scaling, the own residue G_ii vanishes if and only if
`L=p_i=q_i=0`.
These formulas include the genuine own tail columns, never treating them as foreign columns. All tail-block entries are regular after the indicated column scaling.

## 3. Explicit nonzero simultaneous rank

Choose any normalized y_1,...,y_h forming a basis of H. Choose a normalized vector z outside H with z_A=a≠0, and set a core basis
`z_j=(y_j+z)/2 (j=1,...,h), z_*=z`.
It is a normalized basis of the entire x-space with all A coordinates nonzero. Take two core marks per basis vector z_j, with binary coordinates (B,C)=(1,1) and (2,c_j), where c_j=2/3 for j=1,...,h, c_*=1/2. All four scalar types at these core marks are nonzero, and the 2h+2 core marks are independent, since in each A basis coordinate the two binary rank-one directions are independent.

At the limiting conormal with λ00|H=0, the remaining λ00 is determined by L. The two core evaluation constraints for each basis vector solve uniquely for λ01(z_j), λ11(z_j) in terms of λ00(z_j), λ10(z_j) because the 2×2 determinant of their coefficients is nonzero (B1≠B2, both C nonzero). Direct subtraction gives
`λ01(z_j)=α_j λ00(z_j)+β_j λ10(z_j)`,
with `β_j=2(1/c_j−1)` (and a fixed α_j not needed explicitly).
Thus β_j=1 for j≤h, β_*=2. Since y_j=2z_j−z, setting P=λ10(z) yields
`q_j=p_j−P+a(α_j−α_*)L`.
After all core mark constraints and λ00|H=0, the variables (L,p_1,...,p_h,P) are completely free: λ10 is determined by its values p_j on the H basis and P at z, and λ01,λ11 are uniquely solved as above. The map to (L,p_i,q_i) is surjective because q_i has coefficient −1 on P. Imposing parallelism to the nonzero n_i therefore cuts exactly two independent equations, leaving dimension h as asserted. This verifies the rank needed for regular bases of the actual moving conormals at ε=0.

Choose constants u_i=v_i=w_i=i. If a limiting covector of owner i has all h scaled column residues zero, its own G_ii gives L=p_i=q_i=0, hence P=0. All q_j=p_j then follow. For i≠j, the numerator of G_ij becomes 2(j−i)p_j. Every denominator is nonzero as ensured in §1. All p_j then vanish, so the covector is zero. Therefore the h×h residue minor on the h new columns and this owner's h-dimensional conormal is invertible. This holds simultaneously for every owner and any prescribed type of every label.

The rank and residue conditions are nonempty algebraic opens on the rational irreducible incidence of unrestricted core marks, normalized H-basis marks y_i, and nonzero slopes u_i,v_i,w_i with the scalar product distinctions. The dominant projection to the unrestricted core tuples allows simultaneous intersection with the already established core mixed weighted determinant open and the single-fiber restriction opens needed by the heterotypic 2h-tail blocks. We may choose regular rational conormal row bases on pivots nonzero at ε=0. Thus the preceding calculations produce genuine moving pure marks on one common tuple, not different incompatible witnesses.

## 4. Attach to the h-slot mixed weighted square

Assign one of these h new owners to each of the h relation slots, each with relation row e_i. Each owner's h conormal rows then appears only in its own slot. The h new target columns per slot are scaled by ε^{k_j−1}; the limit minor in that slot is invertible by §3. All original core owners and independently chosen pair-block owners have nonzero scalar limits for every type; hence their coefficients on the h new singular columns remain regular before scaling and tend to zero after scaling (all k_j−1≥1). Conversely, singular owners have scalar limits all zero but any older nonsingular-tail target has nonzero scalar limit, so their coefficients there are regular. Core-coordinate coefficients are regular by the pivot choices. Consequently the full enlarged weighted determinant after scaling just the new columns has nonzero limit: block triangular, the product of the original weighted determinant and all h residue determinants. For rigorous iteration, the variables for the h-tail block's residue minors are independent of the parameters of all previously attached tails, once the original core marks are fixed. For each finite h-tail block type pattern the nonempty maximal-rank open of §3 on its product with the original core-mark tuples projects onto a set containing a nonempty open in the original irreducible core-mark space: a nonzero polynomial numerator in the block variables has a nonzero coefficient polynomial in the core tuples. Choose the original core marks from the intersection of these finitely many core opens and the original core mixed determinant open. Inductively fix every previous tail block at a genuine nonzero finite parameter tuple with all its scalar values nonzero and current weighted determinant nonzero. Send only the new h-block parameter ε→0, with all previous tuples fixed. Previous conormal core constraints contain no new tail parameters; those parameters merely determine the additional tail-column coefficients. Hence precisely the triangular argument of this section holds at each attachment, and there is no assumption that independently established pair degenerations on common columns can be combined. Choose a nonzero finite ε retaining the determinant and avoiding all undesired scalar equalities, possible because the required limits are nonzero between old and new blocks. Repeat finitely many times. This proves the unrestricted type/parity theorem without any simultaneous pair-pole assumption.

This adds exactly one ordinary relation label per slot, independent of the types of the h tail labels. Thus the completed mixed-square relation supports still have uniform ordinary count t=(S+h−2)/h and two mixed interval labels, as in the earlier residue-2 proof. All interval projection/containment arguments for arbitrary relation dimension apply without change. This closes the remaining modular parity gap in that fixed-rank family, retaining only S≡2 mod h and a≥h+1. No assertion of full AOP closure or Lean verification.