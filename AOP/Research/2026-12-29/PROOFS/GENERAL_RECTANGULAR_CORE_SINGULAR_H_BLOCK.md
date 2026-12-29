# General full rectangular core: arbitrary h-tail synchronized singular blocks

Characteristic zero mathematical proof, no finite computation. Extends the concentrated (h+1)×2×2 singular block to general full (n,c,2) core with h=(n−1)(c−1). Pending independent audit.

## 1. Setup and actual fiber conditions

Choose three base axes of vector dimensions at least n,c,2, where n,c≥2. Distinguish n−2 A-tail coordinates and c−2 B-tail coordinates to retain full core p=x⊗y⊗(1,C), x∈C^n, y∈C^c; each is normalized at first coordinate 1 with distinguished binary variable A or B at its second coordinate. Put S0=n+c−1, h=(n−1)(c−1), q0=S0+h=nc, r0=nc. Core dimension b0=2nc, so q0=b0−r0. All remaining undistinguished labels keep their two-star pair rows (x_tail,x_tail s_type(v)) with s_A=BC, s_B=AC, s_C=AB, s_D=ABC. Choose r0 arbitrary independent pure core marks, and one seed per tail label, plus coordinate marks on omitted rows just as in earlier two-star constructions. This gives exactly r=N−S−h and the correct quotient dimension q=S+h after all tails. The core dual λ consists of two bilinear forms (F,G) on the x and y spaces, with λ(p)=F(x,y)+C G(x,y). The marked-span and actual homogeneous tangent formula of the earlier charts gives genuine owner conormals: λ annihilates the r0 core marks, its own p and all scalar-fiber derivatives; its own tail-column coefficient satisfies d(λ p)+ρ_i ds_type(i)=0. At a different tail column j it is λ(p_j)/(s_type(j)(i)−s_type(j)(j)). All tail coordinates in the seed chart have the single selected tail variable equal to 1.

Let H_A={A=0}, H_B={B=0}, and let e_A,e_B be the respective unit coordinate vectors. Choose normalized bases u_1,...,u_{n−1} of H_A and v_1,...,v_{c−1} of H_B. There are h owner labels indexed bijectively by pairs (a,b) of those bases. Label i with pair (a_i,b_i) has moving core point
`x_i=u_{a_i}+U_i εe_A, y_i=v_{b_i}+V_i εe_B, C_i=W_i ε`,
where U_i,V_i,W_i are nonzero constants, and the products over the supports of every type are distinct across owners. We can choose U_i=V_i=W_i=i for i=1,...,h. For each target j let k_j be its scalar degree (2 or 3) and σ_j(i) the product of constants at owner i over the support of the type of j.

Set F_i=F+W_i εG. The own point value and derivative conditions in the distinguished extra A-tail coordinates imply F_i(x)(y_i)=0 for all x with the same normalized A-coordinate as x_i; analogously for fixed x_i and y with the B-coordinate of y_i. More explicitly,
`F_i(u_a+U_i εe_A,y_i)=0 for every a,`
`F_i(x_i,v_b+V_i εe_B)=0 for every b.`
At ε=0 these become annihilation by F of the row and column corresponding to the owner's pair (a_i,b_i) in H_A×H_B. There are exactly n+c−3 independent such conditions including the shared own value.

The remaining two scalar-fiber directions in A,B,C are constant independent vectors in the kernel of
`n_i=(1_A/U_i, 1_B/V_i, 1_C/W_i)`,
with the 1 entries indicating the support of the type of owner i. This follows because the gradient of its scalar is ε^{k_i−1}σ_i(i)n_i. Their limiting core derivative conditions give
`(α_{b_i},β_{a_i},γ_{a_i b_i}) ∈ span(n_i),`
where α_b=F(e_A,v_b), β_a=F(u_a,e_B), γ_ab=G(u_a,v_b). Thus all limiting value/fiber conditions number (n+c−3)+2=S0. We will check full independence of these conditions after core marks are imposed; hence actual moving conormal bases can be chosen regular as ε→0.

## 2. Residues with owner-dependent column scaling

Each owner belongs to its single relation slot, so scaling a tail-coordinate column separately in each relation slot is legitimate. For a foreign target j differing in BOTH indices from owner i (a_j≠a_i and b_j≠b_i), scale its column in slot i by ε^{k_j}. The limiting coefficient is exactly
`F(u_{a_j},v_{b_j})/[σ_j(i)−σ_j(j)]`,
because the core evaluation is regular with the stated limit and the scalar denominator is ε^{k_j}(σ_j(i)−σ_j(j)). Call these far columns.

For a foreign target j sharing the first index a_i, scale its column in slot i by ε^{k_j−1}. The exact identity F_i(x_i,v_{b_j}+V_i εe_B)=0 permits subtraction before dividing its core evaluation by ε. Changing x by (U_j−U_i)εe_A, y by (V_j−V_i)εe_B and C by (W_j−W_i)ε gives, in the limit after the subtraction, the numerator
`(U_j−U_i) α_{b_j}+(V_j−V_i)β_{a_i}+(W_j−W_i)γ_{a_i b_j}`.
The actual residue coefficient is this divided by σ_j(i)−σ_j(j). All terms involving a second difference are O(ε²) because the moving row bases are regular. Similarly if j shares the second index b_i, use F_i(u_{a_j}+U_i εe_A,y_i)=0 and obtain numerator
`(U_j−U_i)α_{b_i}+(V_j−V_i)β_{a_j}+(W_j−W_i)γ_{a_j b_i}`.
These are the near columns.

For its own column i, scale by ε^{k_i−1} and use the derivative in a coordinate ξ belonging to its scalar support. The own residue is `−g_ξ/[σ_i(i)n_{i,ξ}]`, where g=(α_{b_i},β_{a_i},γ_{a_i b_i}). By the parallel-normal condition, this residue is zero if and only if all three own components vanish. This handles the own column directly, without identifying it with a foreign one. Every scaled coefficient within the h×h block in each slot is regular with its designated limit.

## 3. Explicit full-rank limiting core conditions and every residue minor

Choose normalized z_A outside H_A and z_B outside H_B with A(z_A)=B(z_B)=2. Define alternative normalized bases w_a=(u_a+z_A)/2 and w_*=z_A of the x-space, t_b=(v_b+z_B)/2 and t_*=z_B of the y-space. Choose r0=nc pure core marks, one for every pair (w_a,t_b) including star indices, with C coordinate equal to −1/d_ab, where
`d_ab=1 for ordinary pair, d_a*=d_*b=2, d_**=4.`
All four scalar types at the core marks are nonzero. The core marks are independent as their x⊗y factors are a basis of the x⊗y space. Their annihilation conditions make G(w_a,t_b)=d_ab F(w_a,t_b) for every pair. Thus F is a free n by c bilinear form and G is uniquely determined by F.

For a fixed owner, impose its limiting row/column conditions on F. They are independent n+c−3 linear equations. The three gradient components α_{b_i},β_{a_i},γ_{a_i b_i} are freely prescribable on the resulting space of F. To see this, one can restrict further to F|H_A×H_B=0. Then expansion of u_a=2w_a−z_A and v_b=2t_b−z_B gives the exact identity
`γ_ab = −2α_b−2β_a+Z,`
where Z=F(z_A,z_B). Indeed 4d_abF(w_a,t_b)−2d_a*F(w_a,z_B)−2d_*bF(z_A,t_b)+d_**F(z_A,z_B) equals (1−2)F(z_A,v_b)+(1−2)F(u_a,z_B)+(1−2−2+4)Z. With F|H_A×H_B=0 the first two terms are −2α_b−2β_a. On this subspace, α_b,β_a,Z can be prescribed independently (x and y split into their H hyperplanes and one outside direction). Hence the two remaining parallel-normal equations are independent modulo the row/column conditions. The limiting core conormal dimension is exactly nc−(n+c−3)−2=h, and the form of the actual moving constraints gives full-rank limit pivots.

Now take a covector in this h-dimensional space whose h slot-residue entries are all zero. The far columns force F|H_A×H_B=0 because the other entries are the own row/column, already zero. The own residue then gives α_{b_i}=β_{a_i}=γ_{a_i b_i}=0, and the displayed identity forces Z=0. For each b_j≠b_i sharing a_i, the near-column residue denominator is nonzero, and with U_i=V_i=W_i=i its numerator is
`(j−i)(α_{b_j}+0+γ_{a_i b_j})=−(j−i)α_{b_j}`.
Hence α_{b_j}=0 for all other b_j. Likewise all β_a vanish using targets sharing b_i. Since F vanishes on H×H, and all α,β,Z vanish, F=0. Its graph relation forces G=0. Thus every h×h residue map is injective, hence invertible, simultaneously for every owner and for any prescribed type pattern.

The residue minors and all core/limit rank conditions are nonempty Zariski opens on the rational irreducible parameter space of original core marks, normalized H_A,H_B bases and slopes with the required products distinct. The exhibited specialization proves nonemptiness. In particular their projections to original unrestricted core tuples contain a nonempty open (use a nonzero numerator and one of its nonzero coefficient polynomials in the block variables). Rational moving row bases regular at ε=0 can be taken on nonvanishing limit pivot charts.

## 4. Weighted extension and rigorous arbitrary-block iteration

Assign the h new owners one each to the h relation slots, with row e_i of the h-dimensional relation matrix. Each owner's h conormal rows contributes the h new columns only in its own slot. Scale each new column-slot pair by ε^{k_j} or ε^{k_j−1} as in §2. All these exponents are positive. Every previous core or tail owner has nonzero scalar limit, so its coefficients on the new singular columns are regular before scaling and tend to zero after scaling. New owners have regular coefficients on all core columns and previous tail columns (previous scalar limits nonzero); unintended cross-block poles therefore cannot occur. In each slot the remaining singular h×h block has an invertible limit. Hence the enlarged full weighted determinant after scaling has block triangular limit, the previous full weighted determinant times the new residue determinants, nonzero.

For any finite number of additional h-tail blocks, choose the original core marks from the common nonempty open of the original full weighted determinant and the block-type-pattern admissibility opens. Conormal core constraints for each new owner depend only on these original core tuples and its own chart, not on any previous tail parameters (other tail parameters merely determine tail-column coefficients). Apply the preceding singular attachment successively, fixing all previous blocks at genuine nonzero finite parameters with their determinant nonzero, then sending only one new block ε→0. Pick a finite nonzero parameter preserving the enlarged minor and all scalar nonzero conditions, then repeat. Therefore the full mixed weighted h-slot square extends by any multiple of h arbitrary tails, one added ordinary owner label per slot per block. This does not require simultaneous incompatible pair-pole degenerations.

Consequently every h-slot full weighted-square property of the general (n,c,2) core extends to arbitrary additional tail distributions with S−S0 divisible by h, preserving the ordinary-label support counts and any specialized support conditions of the core relation matrix. For all-d fixed-rank inference in a large format, the remaining issue is the required relation projection/containment packing for the core support. The next note provides an exact sufficient condition for partial slot widths; no assertion of all e or full AOP closure is made here.