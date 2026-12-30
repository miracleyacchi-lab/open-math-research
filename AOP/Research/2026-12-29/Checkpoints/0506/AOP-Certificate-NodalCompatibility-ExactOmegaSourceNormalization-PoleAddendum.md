# Source normalization of the actual nodal compatibility is exactly ω

This is a short algebraic clarification of the independently established actual all-mark effective-motion theorem and of the all-order quadratic stationary-cycle extension. It is useful for the bounded interface stationary-pole argument: normalization need not involve a root-difference denominator at a limiting accidental shared label. All statements concern the same actual curve-only compatibility, not an additional rank theorem.

Use the actual nodal curve dual H_M(κ), p+q=M−1. Fix a low-low source with row root polynomial E degree p, col root polynomial D degree q and ω=γ/(H_u K_v), where γ=(-1)^M κ and H_u,K_v are root products. Let a highrow root polynomial P degree p+1 and highcol Q degree q+1. Interpolation polynomials U,V have degree ≤p,≤q. Use effective quotient scalar coordinates
    A=U(0)−E(0)U_p,  B=V(0)−D(0)V_q.
Vanishing of these coordinates is precisely the previously proved actual ineffective kernel. The actual HH scalar compatibility is bilinear in U,V and is zero whenever A=0 or B=0 (including the actual occupied HH mixed derivative). Therefore compute it using representatives U=V=1, which have A=B=1.

For U=1 the exact HL nodal polynomial (after the common D factor) is
    R=(z−ω)+rP,    r=ω/[P(0)−κ/D(0)].
Indeed R at every highrow root is z−ω, and its constant is κ/D(0) times its leading coefficient of degree p+1. Analogously for V=1 the LH polynomial is
    L=(z−ω)+sQ,    s=ω/[Q(0)−κ/E(0)].
The denominators are the actual nonzero intermediate Hermite pivot gates.

At empty HH the ordinary degree≤M interpolant of all p+1 plus q+1 value constraints is exactly
    Fbar=z−ω+rP+sQ:
at P roots the row value is L, at Q roots the column value is R. At occupied HH one shared root replaces one duplicate radial value with the actual curve derivative. The derivative calculation from the actual all-order compatibility is still valid: in the true evaluated moved-owner expression F−℘L−ℛR+(z−ω)℘ℛ, the representative interpolants give ℘(τ)=ℛ(τ)=1 and R(τ)=L(τ)=τ−ω. Differentiating cancels terms with ℘',ℛ', leaving the required F'=R'+L'−1, precisely Fbar'. Thus the same Fbar is the unique ordinary degree≤M Hermite interpolant with its actual shared derivative. This argument uses no artificial independence of the shared edge.

Since p+1,q+1<M for p,q≥2, Fbar has zero degree-M leading coefficient. Its residual nodal equation Fbar(0)−κ[Fbar]_M is therefore
    ω[−1 + 1/(1−κ/(P(0)D(0))) + 1/(1−κ/(E(0)Q(0)))]
    =ω[−1+1/(1−γ/(H_i K_v))+1/(1−γ/(H_u K_j))].
The second equality follows since both relevant total polynomial degrees equal M. By bilinear factorization through the genuine effective scalar quotients A,B, the literal residual for arbitrary U,V is exactly this expression times AB. Choosing the scalar compatibility row as the residual constant/top equation of the unique ordinary interpolant is legitimate on the generic actual rank-open; it is an invertible row pivot choice. No Vandermonde source scaling is present.

In the all-order stationary-cycle family, the exact effective A,B are divisible by εt, and their normalized primary leading values can be chosen freely at fixed generic finite labels. Dividing the compatibility row by ε²t² retains the previously accepted normalized T0. Rescale each low-low source coordinate by the fixed nonzero ω to obtain exactly the product-Cauchy bracket. That source rescaling depends ONLY on vertex products, is held fixed by product-preserving stationary twin controls, and neither vanishes nor diverges when a stationary label tends to another owner's label at a pole. Actual interpolation/pivot operations are only performed at finite distinct labels; the limiting comparison concerns the polynomial expressions after these operations. This clarification does not assert that the entire old Hermite pivot remains invertible on the ideal collision boundary.
