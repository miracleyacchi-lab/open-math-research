# Actual multi-coker repair from the designated-owner polynomial graph

This theorem combines the genuine larger-H owner graph (AOP-Certificate-General-H-OwnerGraph-Selected-LowerPrefixes.md) with an exact selectable-diagonal Vandermonde packet perturbation. It is an actual lower/perfect/upper one-owner mixed rank statement in the displayed width gates, not an assumed arbitrary kernel map.

## 1. Literal state and owner quotient

Use a physical even-product core W with selected even factor and additive lower-prefix capacity as in the cited owner graph. Ambient M, w projective dimension sum, C=w−1. Let H satisfy its full owner-support hypotheses, with H>C, and set h=H−C≥1. Physical A dimension n, B dimension m≥2. Use one true own point, inclusive counts P,Q (external B fibers P−1, A fibers Q−1), with P=(M−1)n−H>0 and expected excess e∈Z:
   Pm+Qn+C=M n m+e.
Let d=m−1, α=Q−1. The old radial graph gives actual independent P marks, with designated true owner, quotient Q_poly=C[x]_{<n+H}, and owner residual tangent T0 of dimension n+C containing P_τ C[x]_{<n}, with P_τ degree H having H distinct roots λ all q'-th roots (q'=H+1). Thus Q_poly/T0 is an h-dimensional quotient of C[x]/P_τ, identified by evaluation at the λ roots.

Keep the owner's B label b0 and put external A fibers initially in complementary B' of dimension d. The exact count is
   α n=(n+H)d+h+e.
Set t0=h+e. If t0≤0, the previously established near-boundary direct lower owner-slot theorem proves independence (external packet fits). Suppose t0>0, put t=min(h,t0) and s=α−d≥1. Then
   s n=d H+t0.
We prove exact expected mixed rank in the following width cases:
(A) n≤dH and n≥H(H−1)+t.
(B) n>dH, s=1, d≥H−1.
(C) n≥dH, s≥2.
These are explicit sufficient gates for the repair, not claimed necessary. Case (A) in particular covers both widths sufficiently large for fixed H whenever n≤dH. The graph and all labels are genuine physical points.

## 2. Common private fibers and diagonal coker functional

Use d actual private labels at the B' coordinate vectors b_i:
   E_H−z_i E_0,
with z_i distinct nonzero parameters to be chosen. They are genuine pure because the rotated endpoint words differ in one physical digit. Projection is multiplication by x^H−z_i on A polynomials. These d private fibers have rank d n, and quotienting them gives ⊕_{i=1}^d C[x]/(x^H−z_i), with dim dH.

Let C_mat be any h×H full-row-rank matrix expressing the quotient map from the P_τ root-evaluation coordinates onto Q_poly/T0. A useful exact fact: for t≤h and any H distinct λ nodes, one can choose an arbitrary diagonal multiplier g=(g_λ) so that the t columns
   [g_λ λ^r]_{λ}, r=0,...,t−1,
have rank t after C_mat. Select any t independent rows of C_mat; that t×H matrix has a nonzero t-minor. The H×t Vandermonde in λ powers has every t-row minor nonzero. Cauchy–Binet expansion of the t×t determinant after diag(g) has a nonzero coefficient for the chosen index subset's distinct squarefree monomial ∏g_λ. Hence it is not identically zero. Because λ^{H+1}=1, the H values λ^H=λ^{-1} are distinct; any diagonal g may be realized by evaluating a degree<H polynomial G(z) at z=λ^H (ordinary invertible evaluation). This is an exact diagonal freedom that will be realized by actual private binomials and relation paths, not arbitrarily assigned to a kernel.

## 3. Case (A): consecutive Vandermonde columns, adjustable first shared component

Let F(z)=∏_{i=1}^d(z−z_i). Under case (A), d≥H since n≤dH and n≥H(H−1)+t with t≥1. Choose
   F(z)=z^d+G(z),  deg G<H,
with G still freely variable. This family contains polynomials with all roots distinct and nonzero (take G nonzero constant). That condition is nonempty open in G coefficients, so it can be intersected with the nonzero determinant open in §2.

For shared fiber j=0,...,s−1 use global integer start p_j=j n, c_j=p_j mod H in [0,H−1], T_j=floor(p_j/H). Its genuine W label is E_{c_j}, and its actual B' vector is ∑ z_i^{T_j} b_i. No reduction of p_j modulo dH is needed. Column a=0,...,n−1 has exact private quotient entries
    z_i^{floor((p_j+a)/H)} x^{(p_j+a) mod H},
because multiplying by x^{c_j+a} reduces modulo x^H−z_i. Across all shared columns the integer p_j+a runs consecutively 0,...,s n−1. For each residue r mod H the z power exponents are consecutive 0,...,k_max. Since s n>dH, every residue occurs at least d times; the first d powers give full Vandermonde rank d. Thus the packet is full in Q_poly⊗B' after its private rank is restored, with exact residual kernel dimension t0=s n−dH.

For each residue r=0,...,t−1 the columns of global positions r+k H, k=0,...,d, all occur (r+dH≤L+t−1≤s n−1). The coefficients F_k of F give a true relation on these columns in the private quotient, since F(z_i)=0. Undoing that quotient adds the unique private-fiber compensation. The t such distinct-residue relations are independent (disjoint shared-column supports).

We move only the FIRST shared actual B-label toward b0. Consider the component of the r-th relation within this one fiber j=0. By n≥H(H−1)+t, every position r+kH for k≤H−1 lies in its A columns (≤n−1), while leading k=d never lies there because n≤dH. All intermediate F coefficients H,...,d−1 are zero by construction. Consequently the exact projected owner-slot vector induced by moving this true shared label is
   x^r G(x^H),  r=0,...,t−1.
There is no independent choice made for any of these vectors. The same actual B-label movement gives them all simultaneously.

On P_τ roots these are λ^r G(λ^H), so §2 supplies a G with rank t of their cokernel images. Intersect its nonzero determinant condition with distinct nonzero roots of F as above. With those actual private labels and the same graph owner, the induced kernel→coker map has rank at least t.

## 4. Case (B): one shared label, Chinese remainder kernel

Here s=1, so n=dH+t0 and t0≥t. The one shared true label E_0 with B' vector ∑ b_i projects f∈C[x]_{<n} to its simultaneous residues modulo x^H−z_i. The binomials are coprime for distinct nonzero z_i; since n>dH, the Chinese remainder theorem gives full rank in these rows. Its kernel contains the t polynomials
   F(x^H) x^r, r=0,...,t−1,
with deg≤dH+t−1<n. Each has a unique compensation in private columns after undoing the quotient.

We may choose arbitrary degree-d polynomials F with nonzero leading coefficient and then normalize monic. Because d≥H−1, evaluation at the H distinct numbers λ^H realizes every diagonal multiplier when polynomials of degree≤d are allowed; imposing degree exactly d is a nonempty dense open. The rank determinant in §2 applied to g_λ=F(λ^H) is nonzero, and distinct nonzero roots and nonzero leading coefficient are also nonempty opens in coefficients. Their intersection gives actual z_i and preserves the nonzero rank after monic normalization (common scalar harmless). Moving the sole shared B label toward b0 gives exactly these t kernel vectors in the owner slot. Thus induced rank is at least t.

## 5. Case (C): duplicate two actual fibers, first alone covers packet

Suppose n≥dH and s≥2. Choose z_i distinct nonzero, for example the d-th roots, and the first two shared fibers identical, with W label E_0 and B' vector ∑ b_i (other shared labels arbitrary). The first alone maps A polys onto the simultaneous private quotient by CRT, since n≥dH. Thus the packet is full on B'. For every A polynomial f, the relation of its column combination in first minus its identical combination in second is a true kernel vector. Moving the first shared label to b0 gives exactly f projected there. As n≥dH≥H, the polynomials 1,...,x^{H−1} are available in A and span modulo P_τ. Therefore one can choose h independent owner-coker images, giving induced full coker rank h. This is an upper/perfect case automatically: s n−dH=t0≥n≥H>h. Repetition of external labels is a valid rank specialization; the final nonzero rank minor is genuine.

## 6. Actual multikernel repair and conclusion

At the initial specialization after quotient of the old radial span, the owner residual directions are exactly T0⊗b0, and the external packet fills Q_poly⊗B'. The remaining coker dimension is h, the kernel dimension is t0>0. Vary the one indicated true shared external B-label by adding a scalar η b0. Each selected genuine packet kernel vector then has derivative in the owner slot exactly as computed. In cases A and B their induced rank is at least min(h,t0)=t; in C it is h=t. Fixed invertible row/column changes isolating the initial rank block show that a t×t nonzero minor of the induced kernel→coker derivative yields a rank increase at least t for some η≠0: the corresponding expanded minor has leading term η^t times the nonzero induced determinant times the old invertible block determinant. This is the finite-dimensional first-order rank perturbation argument; no arbitrary free map is assumed.

If e<0 but t0>0, t=t0 exhausts the genuine column kernel, giving exact expected independence. If e≥0, t=h fills the coker, giving full rank. If t0≤0 the separate direct lower theorem applied. Every old graph mark, owner point, private and shared W label is actual pure as proved; varying the B label is legitimate. Restoring the independent old radial span yields the claimed mixed rank.

The additive selected support capacity and width gates remain essential. We do not infer the small-width gaps outside A/B/C, arbitrary odd cores, multiple owners, or any automatic pure global nonperfect closure. No numerical sweep, Lean or novelty claim.
