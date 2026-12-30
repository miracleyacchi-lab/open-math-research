# Shared-incidence Segre rational-normal-curve specialization: exact cancellation and transverse obligation

This records a genuine obstruction to a tempting global extension of the accepted empty-grid HH→LL transfer. It is a failure of one specialization, not a defect result or an obstruction to AOP.

Let W have M dimensions, with arbitrary nontrivial product factors. A genuine pure mixed-radix curve is v(τ)=(1,τ,…,τ^(M−1)): factor i has coordinates τ^(digit times product of smaller radix dimensions), so their tensor has exactly consecutive exponents. Assign an independent scalar τ_e to every actual owner edge of a coordinate A×B degree graph. The same actual W mark then belongs to its row and column, resolving the physical incidence compatibility automatically. On an empty cell, distinct row/col owner edges yield distinct τ, hence ordinary Vandermonde independence.

Consider the empty rectangle of the accepted second-order HH-to-LL proof. Use high row U dimension p+1, high col V dimension q+1, low row U' p, low col V' q, p+q=M−1. Select one actual high-row mark x and one actual high-col mark y whose diagonal A/B motion is enabled; all other motions in this local coefficient are zero. Let U0 be the p high-row labels excluding x, V0 the q high-col labels excluding y. Define covectors

    φ annihilating U0+V0,
    ψ annihilating U0+V',
    χ annihilating U'+V0,
    ℓ annihilating U'+V'.

All four sums have dimension M−1 on the generic empty rectangle. Normalize their scales arbitrarily. Assume φ(x),φ(y),ψ(x),χ(y) nonzero, as holds for distinct generic curve labels. In the source HH relation v∈U∩V, choose its x coefficient to be φ(y) and its y coefficient to be φ(x), since modulo U0+V0 these products agree. The elementary projection formulas in the two direct intermediate spaces give the exact effective coefficient for the selected mark motions

    Γ = φ(x) ψ(y) ℓ(x)/ψ(x) − φ(y) χ(x) ℓ(y)/χ(y).           (1)

This is the accepted physical Schur expression after using the selected diagonal scalar motions, with the stated source and target normalizations.

## Exact common-curve cancellation

If all labels lie on the genuine pure curve, identify covectors with polynomials of degree at most M−1 evaluated at τ. Write A for the degree p root polynomial of U0, B for degree q of V0, D for degree q of V', E for degree p of U'. The four covectors are, up to their nonzero scales,

    φ=A B,  ψ=A D,  χ=E B,  ℓ=E D.

Let x=v(s),y=v(t), with all roots distinct in this empty rectangle. The first term of (1) is, with monic covectors,

    A(s)B(s) A(t)D(t) E(s)D(s) / [A(s)D(s)]
      = B(s)A(t)D(t)E(s).

The second term is exactly the same scalar. Therefore Γ=0 identically for every selected mark pair and all curve parameters. By bilinearity, arbitrary diagonal scalar motion X,Y on the actual high-row/high-col radial labels gives zero HH→LL second-order coefficient on this common RNC specialization.

This negative fact is exact and is not contradicted by the accepted active-three Cauchy/Fourier transfer, whose physical W labels on the chosen empty subgrid need not lie on one such curve. Nor does it prove absence of higher-order repair.

## Actual transverse perturbation derivative (open direction)

Perturb only x in an actual physical W tangent direction q at v(s), keeping all other local rectangle labels fixed. Because x is excluded from U0 and the four cells are empty, all four displayed covectors remain unchanged in this isolated local derivative. Differentiating (1) at the common-curve specialization and dividing by the nonzero common value of its two terms gives

    φ(q)/φ(x) − ψ(q)/ψ(x) + ℓ(q)/ℓ(x) − χ(q)/χ(x).            (2)

If A_s(z)=A(z)/A(s), E_s=E/E(s), B_s=B/B(s), D_s=D/D(s), and the functional ℒ_q of a degree≤M−1 polynomial is contraction with the coordinate vector q, then (2) equals exactly

    ℒ_q[ (A_s−E_s)(B_s−D_s) ].

The product is divisible by (z−s)^2. Hence perturbation along the original curve q=v'(s), or along its radial q=v(s), cannot break cancellation; an actual transverse factor tangent is required. For example vary the index1 component of the least-significant physical factor by relative infinitesimal scale. The genuine tangent q then selects precisely the monomials z^k with k≡1 mod that factor's radix, with evaluation weight s^k. The resulting bilinear polynomial coefficient functional is generally not evaluation or first derivative. It is an exact structured candidate, not an arbitrary direction in W.

A separate issue for any global use of (2): a mark varied for one high-row/high-col coefficient can also occur in the determining covectors of other rectangles. It is not legitimate to hold all those covectors fixed simultaneously. For higher-order or global determinant repair the actual shared graph variations must be included, and owner-cell kernels are still to be coupled. We have not shown that the transverse coefficient matrix has global expected rank.

The accepted product-Cauchy Fourier torus all-rectangle rank theorem remains valid within its true compatible-empty-subgrid gate; this note only prevents using a common RNC specialization as a shortcut to the whole occupied graph.