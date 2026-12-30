# Moving central density: exact coupled exterior pivot on sparse own witness, and genuine method obstruction

30 December 2026 JST. PAPER partial reduction. This is not nonperfect-exterior all-q rank, and not a contradiction to AOP. It identifies why the special coordinate output witness cannot simply be combined with a separate generic exterior rank witness through a coupled diagonal pivot that contains its sparse own Q.

## 1. Original physical family and coupled H_A pivot

Use moving-central local family a=m+4, p=mk+ρ, ρ=k/2+1, e=k−ρ−m, e0=k−ρ=e+m. Prior own quotient uses a fixed A1 line and A2 containing it, t-complete and 2 underadvanced owners. In the special joint e3/e4 core witness after quotient by A1 there are:
- k actual original labels (selected or virtual) with distinct B basis labels b_j and 3-core A projection x_j=(γ_j,γ_j t_j,0,1) in span(e1,e2,e4);
- (m−1)(k−1) row-kill labels, k−1 at each further A basis direction a_i, B hyperplane W_i;
- r'=ρ+m−1 further labels with projected A=e4, B span W, annihilator Q dim e+1.

These exhaust p original owners, with independent last labels. The sparse coordinate own witness further chooses Q basis rows a_j as duplicated pairs and activation rows (previous coordinate-output note). We now choose actual A1 lifts and row-kill hyperplanes to realize an exact exterior diagonal quotient on THIS kind of original configuration, while leaving that own quotient material unchanged.

Fix nonzero lift scalars λ_j for virtual/selected x_j, giving original x_j + λ_j u0, where u0 spans A1. Write Dλ=diag(λ_j). Choose m−1 vectors q_i∈Q with n_i=Dλ^-1 q_i whose restrictions to W are independent, and all n_i entries on selected owners nonzero. This is possible at sparse Q: it contains e+1 independent duplicated-pair coefficient vectors, with distinct coordinate pairs identifying each coefficient (other activation entries arbitrary). Choose λ unequal inside at least m−1 such pairs; projection of Dλ^-1 Q modulo Q then has rank≥m−1 (take pair-difference coordinate functionals, giving independent nonzero multiples for those coefficient directions). For fixed such λ, m−1 generic q_i in Q give independent restrictions n_i|W. Also every coordinate evaluation on Q nonzero, so finite nonvanishing conditions on n_i selected coordinates hold on common open.

Take row-kill hyperplane W_i=ann n_i for each a_i (dimension k−1; contains none of selected b_j), actual row-kill x=a_i with zero u0-lift. Choose m−1 designated extra y_d∈W with pairing matrix n_i(y_d) invertible, possible since these restrictions independent; complete to a basis of W by ρ remaining y'_u. Lift designated extra A factors to e4+μ_d u0 with μ_d≠0, and remaining extra to e4 with zero lift. All are true original pure factors, no change modulo A1. The own row-kill proof permits these choices, since it only needs hyperplanes avoiding selected b_i and extra W span, not particular choice of basis in W or original A1 lifts.

Define fixed covectors φ_i for row-kill directions i≤m−1, with φ_i(a_j)=δ_ij, φ_i(u0)=1, and zero on 3/4-core directions, plus φ_m=e4^* with φ_m(u0)=0. Let H_A=span φ_1,...,φ_m⊂A* dimension m. For T_H=Σ_i φ_i⊗f_i in H_A⊗B*, literal Eval at row-kill labels forces f_i=s_i n_i for i<m. At the k virtual/selected labels it gives f_m(b_j)+λ_j Σ_i s_i n_i(b_j), hence uniquely determines f_m=−Σ s_i q_i when these rows vanish. Since q_i annihilate W, evaluation at designated extra rows e4+μ_d u0 reduces to μ_d Σ_i s_i n_i(y_d), of full rank m−1. So Eval on H_A⊗B* is injective, rank mk. The remaining ρ extra rows have zero on this H_A chart after pivot elimination.

Take ℓ in complementary A* subspace annihilating all a_i row-kill directions and e4 (it has dimensions spanning e1*,e2*,e3*,u0*). On ℓ⊗v, subtract from each remaining extra row u its y'_u coordinate linear combination of the k virtual rows. All H_A terms vanish identically in these reduced rows: the potential lift discrepancy λ_j n_i(j) sums to q_i(y'_u)=0. The literal quotient ℓ-eval rows left are exactly

    M(ℓ) = Y diag_j( ℓ(e4−x_j−λ_j u0) ),

where Y rows y'_u (ρ independent) and the x_j here denote the 3-core projected vectors. Further cleaning of the designated pivots cannot alter these quotient rows since their H_A coordinates already zero. Thus actual unowned column residual via Ann(H_A+<ℓ>) probes, whenever all diagonal entries nonzero, is

    L(ℓ)=diag_j(1/ℓ(w_j)) K_ext,
    w_j=e4−x_j−λ_j u0,
    K_ext=ker Y, dim e0=k−ρ=e+m.

Importantly every y'_u is in W, so **K_ext contains Q** (dimension e+1, difference m−1). It is not an independently free exterior plane. Choices of the W basis/complement allow some containing planes, but do not imply the arbitrary K witness used in separate exterior commutator theorem.

At exact 3-core x_j, w_j have only e1,e2,u0 complementary directions. One can add small e3 components to original virtual x_j, giving fourth free direction and scale ℓ coefficients inversely; prior own lower rank open and residual image near the special coordinate W0 can persist. But K_ext⊃Q remains a true coupling constraint if preserving the quotient setup. No joint exterior transversality inferred.

## 2. Strong obstruction at EXACT sparse coordinate witness

At the lower own coordinate-output witness, let L=(e−2)/2 leftover coefficient indices l. Each basis vector q_l∈Q corresponding to such a coefficient has support EXACTLY the two duplicated physical B output coordinates j_l,j'_l: all activation coefficients a_j on this l were zero. These pair supports are disjoint. In the coupled diagonal family above K_ext⊃Q, so for EVERY exterior last label with any allowed nonzero diagonal scaling, its residual plane contains the corresponding one-dimensional subspace

    diag(1/ℓ(w_j)) q_l,

still supported only on the same two B coordinates. Consider N unowned last labels and q additional actual exterior probes (any last weights, test A vectors whose evaluation follows the ℓ⊗parameter chart). For each l, the independent scalar variables along that line over all N exterior columns form an N-dimensional subspace of the total exterior residual domain. Across distinct l these subspaces independent. Their image in the probe stack is supported in just 2q rows for that l. Therefore the true exterior kernel satisfies the NECESSARY lower bound

    dim kernel ≥ L max(0,N−2q).

This is elementary dimension, does not depend on generic Loewner or Cauchy coefficients. In particular with N≥3k, e0=k/2−1, q=ceil(N e0/k), one has N−2q≥2N/k−2≥4 (rounding can only lower by≤2), and L>0 in moving central family. Thus at THIS exact sparse coupled tuple, exterior saturation at its standalone critical count is impossible with these diagonal charts, regardless of last weights. Likewise generic two-column exterior span in a single final probe already contains each leftover B coordinate pair whenever the two line images independent, so their coker cannot use that W0 direction.

This is a genuine **METHOD obstruction**, not an actual mixed tangent defect: the generic exterior-only commutator theorem used arbitrary original generic owner variables and a different pivot rank witness, and sparse Q is a closed special family. It explains why an exact W0 coordinate image and literal K_ext⊃Q cannot be blindly combined at that same sparse specialization. To pursue joint nonperfect exterior rank through this coupled pivot, one must perturb the own activation coefficient columns so the pair-supported q_l lines no longer exist, and prove the actual simultaneous ext and own residual rank (possibly via normalized first-order Schur transfer). Merely using a separate generic exterior witness relative to fixed W0 does not prove this.

The audited full moving-central PERFECT exterior theorem remains intact: there all own and exterior separate full/independent rank conditions are open in original owner tuple; it does not require coordinate sparse Q fixed. No nonperfect joint rank theorem follows from the present partial chart.
