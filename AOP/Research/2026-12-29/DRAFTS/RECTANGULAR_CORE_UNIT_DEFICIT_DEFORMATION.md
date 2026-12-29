# First-order geometric repair of unit deficits in the rectangular-core partial relation rank

Characteristic-zero symbolic theorem, pending independent audit. An actual pure-mark deformation yields new infinite cases not covered by the coarse support or primal-group count conditions. Full (c,n,2) core, h=(c−1)(n−1), q0=cn, S0=c+n−1, r0=q0, partial relation width e with 1≤e<h. For column-full partial rank use exactly k=ceil(e q0/h) active labels. A resulting witness extends through arbitrary singular h-tail blocks, using e selected owners per block as previously proved.

## 1. Coordinate graph marks and repair hypothesis

Use grid cells (a,b), 1≤a≤c, 1≤b≤n. The full core ambient space is U=(C^c⊗C^n)⊕(C^c⊗C^n), the two binary coordinates. At cell i=(a,b) use pure mark p_i=(E_i,t_i E_i), E_i=e_a⊗e_b. Choose t_i nonzero and pairwise distinct. Their span P is the graph of the diagonal map D E_i=t_i E_i, and quotient Q0 identifies with C^{q0} via (X,Y)↦Y−DX. Owner tangent quotient U_i is exactly its coordinate row and column, dimension S0: vary the binary coordinate to give E_i, the A coordinate to give (t_i−t_{a'b}) E_{a'b}, and the B coordinate to give (t_i−t_{ab'}) E_{ab'}. The scalar differences are nonzero. Thus L_i=ann(U_i) has basis the covectors of every cell outside that row and column, dimension h.

Select k active labels with generic vectors β_i∈C^e, every subset of at most e independent (e.g. Vandermonde); all other relation rows are zero. For cell q let I_q be active owners outside its row and column, and N_q=|I_q|. The initial weighted conormal map at q has rows β_i (i∈I_q), rank min(N_q,e). Thus it has cokernel dimension d_q=e−N_q if positive, or kernel dimension s_q=N_q−e if positive. The entire initial map is a direct sum over q0 coordinates.

Hypothesis: every deficit cell (N_q<e) has d_q=1 and is an INACTIVE label. Each deficit cell q can be assigned a surplus cell p in its same row or column, with at most s_p=N_p−e deficits assigned to a given surplus. This is a finite bipartite matching condition with integer capacities, not an inference that rank follows from a count alone.

## 2. Exact induced kernel-to-cokernel map

For q=(a,b) assigned p=(a',b) in the same column, move the A coordinate of the INACTIVE pure mark q from e_a to e_a+ε e_a'; for q assigned p=(a,b') in the same row move B analogously. Keep its binary t_q fixed. All such perturbations can use the same ε. The marked projection to the first binary summand stays invertible near ε=0. Its graph operator is Y X^{-1}, with X, Y the first and second binary component matrices of the marked basis. At ε=0, X=I,Y=D. Hence ΔD=ΔY−DΔX, and the derivative for the individual q perturbation has only the entry

D'(E_q)=(t_q−t_p)E_p.

The derivatives for multiple perturbations add. Every active owner itself stays unchanged because only inactive labels are moved. For active i, its original quotient tangent direction at coordinate q, when q shares its row or column, has coefficient t_i−t_q nonzero (q is inactive, so q≠i). Applying the differentiating graph quotient gives the first derivative −(t_q−t_p)E_p of this tangent vector. If p also lies in the owner's row/column, there is no conormal derivative from this entry. If p lies outside that row/column, choose a regular conormal basis by fixed free coordinates outside the row/column and solve tangent equations on the remaining coordinate pivots (nonzero at the initial tuple). Its row initially e_p acquires at coordinate q the derivative γ_iq=(t_q−t_p)/(t_i−t_q), from differentiating λ(U_i)=0. No other off-free-coordinate term is induced by this individual mark move, and there is no moving-active-own-tangent term.

Consequently the induced contribution from initial kernel at source cell p to initial cokernel at q is exactly

θ ↦ Σ_{i∈I_p\I_q} γ_iq θ_i [β_i] ∈ C^e/span(β_j : j∈I_q),

where θ is any source relation Σ_{i∈I_p} θ_i β_i=0. The target is one-dimensional; this particular graph perturbation has no other source or target (the graph derivative only has entry (p,q)), so the complete induced first-order kernel-to-cokernel map is the collection of these assigned edges, with direct-sum blocks by source p.

## 3. Actual simultaneous rank via independent scalar poles

For each surplus p with assigned deficits D_p of cardinal m_p≤s_p, choose an owner i(q)∈I_p\I_q for each q∈D_p, distinct among assignments to that source. This is possible greedily since |I_p\I_q|≥|I_p|−|I_q|=(e+s_p)−(e−1)=s_p+1≥m_p. Owners may repeat across distinct sources.

Every t_q for a deficit is an independent inactive-label parameter. Hold active t_i distinct nonzero and all other inactive nondeficit t values fixed distinct from them. Let t_q approach t_{i(q)} independently, say t_q=t_{i(q)}+δ a_q with distinct nonzero a_q if multiple q have the same limit. The assigned source p is surplus, hence is not a deficit, and t_p is fixed. Also i(q)≠p since i(q)∈I_p. Thus t_q−t_p has nonzero limit. Scale the one-dimensional cokernel output for q by δ; the limiting induced map now keeps just c_q θ_{i(q)}[β_{i(q)}] with c_q nonzero. The target class is nonzero because |I_q|=e−1 and i(q)∉I_q, and every e-subset of the generic β vectors is independent.

For source p, the projection from ker(β_i : i∈I_p) to the m_p distinct selected coefficients θ_{i(q)} is surjective: deleting those labels leaves at least e independent spanning rows, so any prescribed deleted coefficients can be compensated by the remaining rows. Therefore this scaled limiting induced map is onto the entire initial cokernel. Its nonzero minor proves the rational first-order map onto at genuine finite nonzero distinct choices of all t_i. The scalar collisions are only a proof of nonzero of a rational minor, evaluated later away from collisions; no degenerate tangent chart is asserted valid.

Fix such a scalar tuple. The actual marked ε deformation has maximal rank e q0: isolate an invertible maximal initial minor of the weighted map, perform Gaussian block elimination around it for ε small, and the complementary kernel/cokernel block has first coefficient exactly the above induced map from ker(A0) to coker(A0) of A'(0). Its onto coefficient produces a nonzero full-target determinant leading term, times the original nonzero minor. Thus finite nonzero ε gives full column rank of actual conormal rows on the genuine moving pure-marker tuple (and all tangent pivot rank conditions remain open). No rank is claimed from only a hypothetical matrix deformation.

This is a partial e-slot column-full core witness with exactly k active labels and all marked pure points continuously included in P. The resulting nonempty open intersects the previous generalized singular-block admissibility opens in the unrestricted original core tuple space, with the active relation matrix fixed. Extend by arbitrary h-tail blocks with e selected owner labels per block, getting exactly ceil(e q/h) active labels on the enlarged q-dimensional quotient and the expected fixed-rank column-full result by the earlier full/partial grouping. There is no assertion for multi-unit deficits, active deficits, or lack of a matching. If instead the matched capacities exhaust every source kernel dimension, the same limiting map is injective and proves row-full maximal rank (not used for the infinite family here).

## 4. Explicit infinite new family, no finite search

Take c=4, n=3m+1 with m≥4. Then h=9m, q0=12m+4, S0=3m+4. Set e=3m+1 and k=ceil(e q0/h)=4m+3, t=k−e=m+2. Use zero-based row and column labels and the following active grid:
- row 0, columns 0,...,m;
- row 1, columns m+1,...,2m+1;
- row 2, columns 2m+2,...,3m plus columns 0,1;
- row 3, columns 2,...,m+1.
The first three rows have m+1 labels, last row m; columns 0,...,m+1 have two active labels, remaining columns one. At cell (a,b), N_ab=k−rowload_a−colload_b+1_active. Thus e−N_ab=rowload_a+colload_b−1_active−t. The only deficits are exactly unit inactive cells in the high-row/high-column submatrix:
- row 0, col m+1;
- row 1, cols 0,...,m;
- row 2, cols 2,...,m+1.

Every active high-row/low-column or low-row/high-column cell is surplus1. Match row0 deficit to row3 in col m+1. Match row1 deficit at col2 to row3 col2; match the remaining m deficits of row1 bijectively to its active low columns m+2,...,2m+1. Match row2 deficit col3 to row3 col3, and its remaining m−1 deficits bijectively to its active low columns 2m+2,...,3m. The three row3 indices m+1,2,3 are distinct because m≥4. Thus all 2m+2 unit inactive deficits are matched to distinct surplus1 cells. This verifies the geometric repair hypotheses for every m≥4.

The preceding elementary tests do not cover this family: floor(q0/S0)=3 and k=4m+3>3t=3(m+2) for m≥4. Coarse projection packing uses C=q0−k=8m+1 and h−e=6m−1. With c=4,n=3m+1, the floor bound is floor((3m+1)(6m−1)/(3m))=6m, so L_C=2m+1 and cL_C=8m+4>C. With c=3m+1,n=4, the floor bound is 8m−2, L_C=3 and cL_C=9m+3>C. Hence genuinely new beyond both sufficient tests.

Take arbitrary base dimensions containing this core with S−S0 divisible by h and arbitrary tail types. For fixed rank r=N−S−h and any last d for which ell=r−d≡e mod h and hr≥ell q, expected rank follows by singular extension and full/partial grouping. The full conjecture remains open.
