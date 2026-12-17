# Single normalized source bridge for SIX_ONE §2

For the odd recipient let p be its assigned source labels, ℓ∈{6,7} the remaining third dimension, and K the middle quotient dimension. The previously checked gate gives q=floor(p/ℓ)≥2 and 2p≤Kℓ. Write p=qℓ+v. The v=0 layout uses disjoint widths w₀=w₁=q. Otherwise w₀=q+1 and w₁ is q+1 or q+2; the adjacent bins share exactly physical column q. Earlier kernels prove these two literal evaluation lists are independent on one common tuple of distinct nonzero t and associated z.

Use the same t for source slopes. Set a=w₀+w₁−1, and solve the transposed Vandermonde problem
    Σ_i w_i t_i^j = [j=a]   (0≤j<p).
Then w is nonzero and sum-zero. The largest exponent needed is w₀+2w₁−2<p by ℓ≥6, q≥2, and the two width formulas. Consequently moments never wrap around. Define the middle marks by
    Y_i = Σ_s e_{J₀(s)}t_i^s + η Σ_s e_{J₁(s)}t_i^(w₀+s).
Taking velocity t_i^w₁, the completed divided differences have coefficients Σ_{r=0}^{w₁−1} t_j^r t_i^(w₁−1−r). Their w-weighted sum is exactly η Σ_s e_{J₁(s)}t_i^s: a first-bin monomial never reaches the marked moment, while a second-bin monomial reaches it once, at r=w₁−1−s. This uses the actual assigned labels, not two independent source factors. The diagonal term is an ordinary-row multiple.

Divide the derivative rows by nonzero η. The joint row-value map is then A+ηB, where A is the previously verified literal layout. A fixed right inverse to A yields an endomorphism of the row target with determinant polynomial equal to 1 at η=0; choose η nonzero off the finite root set. Multiplying the second row list back by η does not change independence.

This proves the normalized source statement for one recipient. To obtain full SIX_ONE one still needs to realize the common line w (padded by zero off its cluster) in the actual two full maps, complete with ordinary exterior rows, take the full pivot/slope collision/radial limits in their required order, and intersect all receiver opens in the same parameter family. None of these global assertions follows from a local row count.
