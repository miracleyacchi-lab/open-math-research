# Tilted missing columns and arbitrarily many donor pools

Target: RECT-H3, Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Partial paper proof over the complex numbers. Research snapshot `5509256661a2cf8821fc010142925b58d8e00cc4`. The pole construction and the all-c assembly extend [the multi-donor paper](../pole-multi-donor-rounding/PROOF.md) and [two groups per row](../two-donor-groups-per-row/PROOF.md); the new points are the two independent tilts of each nonreceiver row, which remove the old majority-size requirement, and cyclic assembly with no fixed cap on groups per row.

## Theorem

Let 4 ≤ a ≤ b, 2 ≤ p < b. Set

    L=a+b−2, E=L+p, n=ab−E, K=floor(E/p), d=E−pK,
    M=b−p, g=p/gcd(p,d), h=ceil(g/(a−2)).

Use gcd(p,0)=p. Assume one of the following:
* h=1: set u=max(0,ceil((K−d)/(p+1))) and require M ≥ (p+1)u+d.
* h≥2: set u=max(0,ceil((K−d)/p)) and require M ≥ h(pu+d).

Then for **every** positive c the sum of n general affine Segre tangents in a by b by c has dimension min(abc,n(L+c)). This includes the fixed-grid H3 conclusion whenever n is the official expected rank. No further divisibility, slack, or parity hypothesis.

The simpler sufficient condition M ≥ h(K+p) implies these tests by rounding. For example if 3 ≤ p ≤ a−2, b ≥ 2p+15 suffices even when a=b: h=1 and K ≤ 1+(2b−2)/p, while b(p−2) ≥ 2p²+p−2 for those p,b. More generally each fixed a,p works for all sufficiently large b: h<p and K=b/p+O(1). These are sufficient ranges, not an assertion of priority or sharpness.

## 1. Desired local map and layout

For n general pairs (x,z) of dimensions a,b put U equal to the bilinear forms vanishing on the pairs, and V_j the forms in U annihilating both factors of pair j separately. Then dim U=E, dim V_j=p by generic independent rank-one cuts, also after quotient by the two factors of one point. For 1 ≤ m ≤ g take m disjoint K-sets of labels J_l and q distinct extra labels t_j, with 0 ≤ q ≤ ceil(md/p). We will show that H_l=sum over J_l of V_i has dimension pK and that the map

    ⊕_l ann(H_l) → ⊕_j V_(t_j)^*,
    (w_l) ↦ (Σ_l C_jl w_l restricted to V_(t_j))_j

has rank min(md,pq) for general scalars C_jl. Annihilators are in U*. If d=0 only independence is needed.

Use an (a−1) by (b−1) grid omitting p−1 positions H of one row t. The other columns form G of size M. For each nonreceiver row i use h disjoint pools B_l in G of size P=pu+d, with different indicator values η_ik on different pools and a further value on all unused positions. The pools may be reused in different rows. Put v=K−u. With h=1 the single group in a row uses v majority marks in its pool and u centres in the complement. With h≥2 each group uses v marks in its own pool and u centres in the next pool cyclically. They can be chosen disjoint since P≥K in this case. Assign the m groups to the available h(a−2) places using dummy groups for the unused places, and the q receivers to good positions in row t (q≤d≤M). For u>0 we will specify the centres more precisely below. In both layouts v≥3, since

    pv = M−P+C0,   C0=a+2p−2 > 2p.

## 2. Tilted grid and regular limits

Use bases indexed by ordinary rows, columns and one extra coordinate * on each side. For i≠t write f^i_k=f_k+β_i f_* for all ordinary k, including H. For scalar, vector and row parameters use these actual factors:

    i≠t, k∈G:  x_ik=e_i+α_ik e_*+ε_i η_ik e_t,   z_ik=f^i_k+Γ_ik · f^i_H;
    i≠t, l∈H:  x_il=e_i+α_il e_*+ρ_il e_t,        z_il=f^i_l;
    k∈G:        x_tk=e_t+α_tk e_*,                 z_tk=f_k+β_tk f_*+γ_k · f_H.

Here Γ_ik and γ_k have p−1 components. Use coordinates U_i=F(e_i,f_*), W=F(e_*,f_*), τ_l=F(e_t,f_l), and the b−1 values of F(e_*,-) on ordinary columns. These E coordinates solve all scalar cuts uniquely on an open chart: solve row t first, then each row's H columns, then its good columns. For each donor row s we can replace the b−1 column coordinates by V_k=F(e_*,z_sk), including its H columns, and replace τ_l by τ'_l=F(e_t,f^s_l), an invertible change. A conormal at (s,j), j good, uses W,τ' as free parameters on a nonempty open at ε=0. A receiver (t,j) uses W and F(e_*,f_H). To check these charts set Γ=ρ=0, take distinct row constants β_i, distinct α's within each row and generic β_tk, γ_k. At (s,j) the row tangency and all row-s cuts give V=0, U_i=−α_ij W for i≠t and

    U_t=−α_tj W−γ_j·τ'/b'_tj,  b'_tk=β_tk−β_s(1+Σ_l γ_kl).

At (t,j), distinct α_tk and row tangency give F(e_*,z_tk)=0 for every good k, so all the good-column values are determined. Row tangency gives U_t=−α_tj W and τ_l=−α_tj F(e_*,f_l); the other U_i are determined by the remaining column tangency, with coefficients β_tj−β_i(1+Σ_l γ_jl). Thus all charts exist simultaneously on an open at ε=0. The dimension lower bound p and nonzero minors give regular normalized bases there. We work throughout with this open, allowing separate limits that witness individual nonempty conditions.

Exactly, at a donor (s,j), comparing row tangency with the cut at (s,k) gives

    (α_sj−α_sk)V_k + ε_s(η_sj−η_sk) F(e_t,z_sk)=0   (k good),    V_j=0.

Divide precisely the M good V rows by ε_s in the matrix of basis columns of the K conormals of this group. Their regular limits follow from this identity, also if the other ε's vary. In the pool B of the group the v majority marks contribute zero since all indicators there agree. The remaining M−P+C0=pv rows on those marks form a square matrix.

## 3. Why the square minor no longer needs v≥a−1

Prove this open separately for a chosen row s and chosen group at ε=0. Specialize β_s=0, Γ_sk=0 and let all ρ_sl tend to zero. At a majority position j we have

    V_l / ρ_sl = −τ_l/(α_sl−α_sj)   for l in H

by row tangency and the H cuts. Scale these p−1 rows by the indicated inverse ρ before passing to the limit. Then V=0 in unscaled coordinates, U_s=−α_sj W, and U_t=−α_tj W−γ_j·τ/β_tj. For every other i≠s,t put B0=β_i≠0. Its H cuts give F(e_i,f^i_l)=−α_il B0 W−ρ_il(τ_l+B0 U_t). Using the cut at (i,j) and F(e_i,f_j)=0 gives

    U_i = −α_ij(1+Σ_l Γ_ijl)W + Σ_l Γ_ijl α_il W
           + Σ_l Γ_ijl ρ_il (τ_l/B0+U_t).

Consequently this row of the square minor can be prescribed generically on **all pv columns**. For each j the map from Γ_ij to the τ coefficients is an invertible diagonal scaling followed by the rank-one modification with rows e_l/B0−γ_j/β_tj; nonzero determinant is generic. The independent variable α_ij supplies the W coefficient, as 1+Σ_l Γ_ijl is generically nonzero. Choices are independent across j and i. The normalized chart for this conormal is valid here: the displayed equations solve the two tangencies uniquely for any W,τ near this specialization, or equivalently the needed minors are nonzero already at Γ=ρ=0. The additional open conditions for other marks may be intersected after establishing this square minor.

Now take α_sk=ξ_k, β_tk=−1, α_tk=ξ_k^(pv), γ_kl=ξ_k^(lv) for distinct generic ξ. On good rows outside B the scaled derivatives on majority columns, up to nonzero row factors and fixed column signs, are evaluations of the pv polynomials

    (X^(lv)−ξ_j^(lv))/(X−ξ_j),    l=1,...,p, j a majority label.

These form a basis of the polynomials of degree <pv by descending through the degree blocks of length v, whose highest v coefficients give Vandermonde matrices. Of the C0 other rows, W,U_s,τ_l,V_l/ρ_sl and U_t give 2p+1 independent functionals. Indeed there are two independent rows on W, two on each τ family, and on a τ family U_t contributes the third independent rational function among 1, 1/(ξ_sl−X), X^(lv) (here ξ_sl denotes α_sl). Generic evaluation at v≥3 points preserves this independence. The a−3 free U_i rows just proved complete C0 independent rows. All these fixed rows are chosen without the outside good ξ's. Modulo them the polynomial evaluations still span the quotient dual, so M−P generic evaluations complete the square minor. Nonzero scaling limits imply a nonzero unscaled minor for suitable nonzero ρ_sl. This proves the claimed nonempty open separately for every group.

## 4. Simultaneous pool poles

Independently witness the open condition on the P pool rows and pu centre columns and their residual receiver map; do not require the square minor in this witness. Put ρ=0, retain arbitrary Γ, and take ε=0 in the scaled chart. Then V=0 in unscaled coordinates and

    U_t=−α_tj W−(γ_j−Γ_sj)·τ'/b'_tj.

Thus on pool row k and centre j the p entries are, up to a nonzero row factor and signs, the difference of

    A_sk = (α_tk, (γ_k−Γ_sk)/b'_tk)

and A_sj divided by α_sk−α_sj. On the receiver basis (W,F(e_*,f_H)) the good V_k restriction is, for every receiver label,

    G_sk = (β_s(1+Σ_l Γ_skl)−β_tk, Γ_sk−γ_k).

Indeed F(e_*,z_tk)=0 for every good k. For fixed generic β,γ, varying Γ_sk gives independently at each (s,k) every vector on the affine hyperplane G_0−β_s Σ_l G_l=−b'_tk≠0, hence a dense open of projective directions.

In each pool reserve d positions, and partition its other pu positions into u clusters of p. For h≥2 in each cluster of each pool choose one centre for the preceding group; majority labels avoid those centres. For h=1 assign the u external centres to the u clusters. Within one row let α_sk approach the same limit on cluster number j in every pool and its assigned centres, with distinct first-order offsets; different cluster numbers and reserved positions stay separated. Each group has precisely one centre per cluster and each such centre creates leading poles on the p positions of that cluster in its own pool. Each p-by-p numerator is generically invertible since for that one group the A_sk's can be chosen freely on distinct positions, using α_tk and Γ_sk. These finitely many individual nonvanishings coexist even if groups use the same row or column parameters. Rescale the pivot rows by the pole parameter: the pivot part tends to invertible block diagonal, the reserved entries before rescaling remain bounded. Hence the original pool column space tends to the coordinate space on nonreserved positions and its annihilator to the d reserved covectors. When u=0 the assertion is immediate.

Assign the d reserved slots of each group successive colours in the periodic sequence 1,...,p over all m groups. They are distinct slots (row,column), so the corresponding G_sk can be made arbitrarily close projectively to these coordinate directions simultaneously. This approximation is compatible with generic pole numerators by density. For a q-by-m scalar matrix with all minors nonzero the colour limit has rank Σ_l min(q,N_l)=min(pq,md) since the counts N_l differ by at most one. A nonzero minor persists for nearby choices and small nonzero pole parameters. Thus the pool rank and receiver-map rank hold on a nonempty open of the scaled-limit parameters. Here we used only the annihilators of the **pool** matrices, which are defined without the square-minor condition of §3.

Intersect that open with the finitely many square-minor opens from §3. Now the scaled-limit full group matrix has rank pK, and its annihilator consists exactly of the pool covectors annihilating the centre columns. By a nonzero pivot minor this basis lifts regularly to small nonzero ε. Returning to unscaled coordinates multiplies good-row covectors by 1/ε_s; multiplying the whole basis by ε_s gives the same limiting pool restrictions. This proves the local map rank for actual factors. Generic relabelling and finite intersections give it for all desired disjoint sets, with a separate coefficient matrix per group of sets.

## 5. All c

Quotient by the n-dimensional span of the pair tensors tensored with the c-axis; the quotient arms have the form R_i tensor y_i with R_i=ann(V_i) in U*, dimension L. Every pair of V_i is independent by the local result. For c≥n use distinct coordinate directions; for n≥2c place two marks on each axis coordinate, filling the quotient. Otherwise use D=n−c double donors and S=2c−n single receivers. Each double fills its own coordinate and has overlap of dimension L−p=p(K−2)+d. Move one actual y factor of each double by adding receiver coordinates with scalar coefficients. Differences of equal directions from the overlap act on exactly those receivers with no donor component.

Each double can first cover K−2 private receivers by independence; fewer if all receivers are already covered. If S≥D(K−2), the remaining kernel per donor is ann(H_l), of dimension d. Partition donors into groups of g and at most one smaller group. The local result covers gd/p whole shared receivers per full group, and all whole slots plus any final partial slot for the smaller group, stopping when the available receivers are exhausted. The full-group capacities are integral, so the total additional rank is precisely min(pS,D(L−p)). This yields quotient rank min(cE,nL), hence the theorem. The original full Jacobian at the H3 value of n has a nonzero abc-row minor of degree ≤2abc. Iterated univariate interpolation supplies factors in {0,...,2abc} fixed before the universal tensor.

No claim for the complementary parameter region, no Lean verification, no official submission. In particular this argument is not a general proof when p≥b.
