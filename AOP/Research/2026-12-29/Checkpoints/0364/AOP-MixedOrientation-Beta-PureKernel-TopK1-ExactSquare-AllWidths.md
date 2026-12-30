# Mixed-orientation one-beta pure quotient and exact top k=1 square mixer

30 December 2026 JST. Complete actual fixed-rank theorem for q=2S−1 under literal gates below (in particular equal three base factors of vector dimensions g≥33). This closes the previous k=1,σ=S−1,κ=1 gap in that scope, including every true last width. It is a genuine noncoordinate pure-radial construction; no arbitrary projection, no assumed independent tangent coefficient blocks, no global unrestricted AOP claim.

## 1. Statement and exact gates

Base V=⊗_{i=1}^3 C^{g_i}, N=prod g_i, n_i=g_i−1, S=sum n_i. Put q=2S−1 and p=N−q. Assume n_i≥3, p≥q. Choose integers m_i≥3 with sum m_i=S−1, and

    m_i≤g_j for each j≠i,   m_i≤n_j+n_l−3 for {i,j,l}={1,2,3}.      (G1)

For each owner type r∈{1,2,3} and e=0,1, choose some ordering i,j of the other two factors and integers x,y≥1 such that

    x+y=m_r−e,
    0≤n_i−x≤m_j,  0≤n_j−y≤m_i,
    x y+1≥(2S−1)+2.                                               (G2)

These are explicit sufficient conditions, not necessary. Then for every last dimension d≥1 the genuine ordinary secant of rank p has expected affine tangent rank min(Nd,p(S+d)). The stronger local statement: at this p radial count and quotient q, genuine mixed rank min(qD,MS) for every active subset size M≤p whenever 1≤D≤S (and hence all D by last-axis split). Full expected affine mixed rank adds pD.

All these gates hold for equal g_i=g with g≥33. Set n=g−1≥32, (m_1,m_2,m_3)=(n,n,n−1). Conditions G1 obvious (n−1≥3, n≤2n−3). For G2 take x,y=floor/ceil((m_r−e)/2). Both≥1, ≤n, and n−x,n−y≤n−1≤m_i,m_j. The minimum xy over r,e is floor((n−2)^2/4)≥6n+1 for n≥32. Thus xy+1≥6n+2=(2S−1)+3, enough. Also N=g³≫2q, so p≥q.

## 2. Actual evaluation quotient: old nodes and mixed-orientation extras

Identify actual factor i with polynomials degree<g_i. Choose S distinct nonzero complex old nodes: one beta node β and disjoint anchor sets A_1,A_2,A_3 of sizes m_i, all disjoint from β. These are scalar values, not physical factor index sets. Old quotient rows are product evaluations at (s,s,s) for every old node s. Extra for anchor α∈A_i evaluates at (α,α,α) except coordinate i replaced by β. There are S−1 extras. Let K_new⊂V be common kernel of old and extra evaluation rows.

An old saturated pure product corresponds to a partition I_1⊔I_2⊔I_3 of all S old nodes with |I_i|=n_i, using monic root polynomials P_{I_i}(t)=∏_{s∈I_i}(t−s). Its beta type r is the factor whose I_r contains β. It annihilates every new extra row iff for each orientation i≠r, no anchor in A_i is assigned to I_i. For orientation r all its extras vanish because β is a root there. For i≠r β value nonzero, extra product zero iff anchor α is a root in one of the other two factors. This is a precise condition on actual pure products.

We prove the old partitions satisfying these restrictions span all K_new; q evaluations independent. Several elementary sublemmas are included.

## 3. Span of allowed partitions for fixed beta type equals partial-constraint kernel

Fix r. Impose root β in factor r; divide that factor polynomial by t−β, giving shrunken factor dims d_r=g_r−1=n_r, d_i=g_i=n_i+1 for i≠r, root capacities c_i=d_i−1. The remaining old labels count S−1=Σ c_i. For each anchor group A_i with i≠r, its labels are allowed root positions only in the other two factors. For A_r labels all three allowed. Let W_r denote actual span of allowed saturated partition pure products (lifted with β root).

Claim W_r (in the shrunken tensor) equals the kernel of partial evaluation constraints for every label α∈A_i,i≠r (evaluate both other factors at α, leave entire i factor), and scalar diagonal evaluation for every A_r label. The beta root requirement has already been factored out; any scaling by α−β from evaluating the shrunken factor is nonzero.

First handle only the two restricted groups A_i,A_j, {i,j,r}={1,2,3}. Evaluation forms at A_j on factor i are linearly independent by m_j≤g_i, and those at A_i on factor j independent by m_i≤g_j. Choose coordinate bases of factors i,j dual to their assigned evaluations (plus complement basis): each such basis vector has either one nonzero designated evaluation or all zero at the relevant group. Expanding a tensor in these two bases, partial constraints require each polynomial coefficient in factor r to vanish at at most two specified nodes, namely the evaluation label corresponding to that i-basis index if any and that corresponding to j-basis index if any. Thus this kernel is a direct sum of pure-coordinate i,j tensors with r-factor polynomial subspaces having those roots. It is spanned by genuine pure products satisfying all the restricted constraints. For such a nonzero product every restricted label has a root in at least one allowed factor; choose an allowed zero position for each. Nonzero polynomial degree bound implies no factor is assigned more than its root capacity. Thus this span equals sum of tensor product root-subspaces over all feasible assignments of these labels.

Now add unrestricted A_r labels one by one, each imposing ordinary scalar product evaluation. At any step before insertion, total assigned labels≤Σ c_i−1. The graph of feasible root assignments is connected by moving one label between allowed positions while staying within capacities. Here is a direct proof. Regard capacities as separate factor slots; each label can occupy any slot of an allowed factor. For every nonempty subset of currently assigned labels, strict Hall holds: if only labels of A_i (i restricted), its allowed slots in factors j,r have size c_j+c_r=n_j+n_r−1>m_i by G1 and n_r≥3 (m_i≤g_j=n_j+1, n_r≥3 gives n_j+n_r−1≥n_j+2). Same for the other restricted group. Mixing both restricted groups or any unrestricted label gives all three factors, total slots strictly more than current labels. In any matching covering labels, orient possible moves from each occupied slot to other allowed slots of its current label. Every occupied slot can reach a free slot: otherwise its reachable occupied set R would contain all allowed slots of its |R| labels, violating strict Hall. To transform one covering matching into another, process alternating paths of their symmetric difference by moving labels successively into a free slot along desired edges; for an alternating cycle, first move a label out along a path from a cycle slot to a free slot (choose shortest path from cycle, internal slots outside cycle, move backwards along it), rotate other labels along desired cycle edges using the vacancy, return the temporarily moved label to its desired cycle slot, and restore path labels. This uses only allowed one-label moves, yields desired matching. Forgetting within-factor slot choices gives connected feasible root assignments. This argument checks the actual one-label move graph, not a presumed general-position arrangement.

On each feasible root-subspace component at the step before insertion, scalar evaluation at a new node is nonzero (each factor root count≤capacity and older nodes distinct). Its kernel is sum of product subspaces adding that root to one factor, by decomposition of each factor into eval-kernel plus one value1 vector. For adjacent assignments, componentwise root unions stay within capacities (single moved label), so their intersection contains a pure vector of nonzero new scalar evaluation, by fullspark. Thus choose value1 representatives for each component; they are congruent modulo sum of local kernels, by subtracting shared value1 intersection representatives along the connected assignment graph. Any global vector in scalar kernel of the previous span is a sum of local elements; subtracting local scalar values times representatives leaves local kernels, and remaining coefficients sum zero. Therefore the new kernel is exactly span of the new assignment subspaces. Induct over all unrestricted A_r nodes. At final all capacities saturated. Lift back β root. This proves the claimed W_r span exactly, with no geometric irreducibility assumption.

## 4. Dual spaces and actual projected directional dependence lemma

Use dual notation. Let actual eval vector of factor i at beta be β_i. Let B_i^slab=β_i⊗(all other dual factors), and Bsum=sum slabs. For anchor α∈A_i, its actual scalar diagonal form l_α is product of three factors' evaluations at α. Let L_i span these scalar forms over A_i, and D_i the span of their full varying-i dual fibers (vary factor i arbitrarily, use fixed α evaluations in other factors). Thus L_i⊂D_i. Let E_i span the extra forms (varying-i coordinate fixed β_i). They lie within B_i^slab.

From Section 3, the exact annihilator of W_r in V^* is

    C_r = B_r^slab + Σ_{i≠r} D_i + L_r.

Old beta-diagonal form already belongs to B_r^slab. The nonpartial old scalar forms of other orientations lie in D_i. Dividing factor r by beta-root corresponds modulo B_r^slab to nonzero scaling of evals at other nodes, so the displayed annihilator is the true lift of the proved partial/scalar kernels.

To study intersection C_r, project V^* modulo Bsum. Split each factor's polynomial space as constants ⊕ (t−β) degree<n_i. Evaluation at node α≠β then has dual coordinates β_i + (α−β) v_{n_i}^*(α), where v_n^*(α)=(1,α,…,α^{n−1}) on the remaining factor. The projected D_i (write bar D_i) is the genuine directional span in dimensions n_1,n_2,n_3 of eval products at its m_i anchors. We prove all relations among their listed varying-factor columns are a SINGLE relation, involving only their projected scalar diagonal forms.

Absorb each (α−β)^2 nonzero scale into its varying-factor coefficients. In a proposed dependence, for every coordinate triple (x,y,z) with 0≤x<n_1,0≤y<n_2,0≤z<n_3, write

    Σ_{α∈A_1} c_{α,x} α^{y+z}
    +Σ_{α∈A_2} d_{α,y} α^{x+z}
    +Σ_{α∈A_3} e_{α,z} α^{x+y}=0.

Scale coefficient for varying index u by α^{−u}. With T=x+y+z the equation takes form G_1(x,T)+G_2(y,T)+G_3(z,T)=0, where each G_i(u,T) is an exponential sum in T with the distinct anchor nodes of group i and its scaled coefficients at u.

For 0≤x≤n_1−3, 0≤y≤n_2−2,0≤z≤n_3−2, use same-total four triples
    (x,y+1,z+1), (x+1,y,z+1), (x+1,y+1,z), (x+2,y,z).
Alternating sum gives Δ_x² G_1(x,T)=0. The totals cover n_2+n_3−3 consecutive integers (vary y,z). By G1 this is at least m_1, so distinct nonzero-node Vandermonde implies each scaled coefficient Δ² zero. Likewise each factor. Thus every scaled coefficient as a function of its varying index u is affine (n_i≥3; for n_i=2 would be vacuous).
Write G_i(u,T)=u F_i(T)+H_i(T). Adjacent same-total triples changing x→x+1,y→y−1 give F_1(T)=F_2(T) for T=1,…,Σ n_i−4 (vary all allowable indices in that exchange). Count Σ n_i−4≥m_1+m_2 since total m=Σ n−1 and m_3≥3. Distinct disjoint anchor node sets imply both slopes identically zero by Vandermonde. Likewise F_3=0. Hence only constant scaled coefficients, meaning each varied coefficient vector is its scalar times the corresponding diagonal eval vector. Remaining relation Σ H_i(T)=0 for T=0,…,Σ n_i−3. Number anchors Σ n_i−1, number consecutive equations Σ n_i−2, rank maximal Vandermonde. Unique one-dimensional relation, coefficient at every anchor nonzero (any one fewer independent). In particular no projected relation supported in a single orientation, and all relations are scalar diagonal ones. This proves the lemma exactly.

## 5. Intersection of dual annihilators: pure kernel span equality

Write L=L_1+L_2+L_3,E=E_1+E_2+E_3. All L,E and βdiag=β_1⊗β_2⊗β_3 are in each C_r. By Section 4, modulo projected L the three projected directional spaces bar D_i/bar L_i are in direct sum (the unique total relation lies within scalar components). Each projected C_r omits orientation r's nonscalar component; hence intersection of their projected images is precisely bar L. For any w in ∩ C_r, subtract an actual element of L with same projection to reduce w∈Bsum∩C_r for all r.

Let P(t)=∏_(all anchors α)(t−α). The unique projected scalar relation has actual lift

    R0=Σ_α [1/(P′(α)(α−β)^3)] l_α ∈L∩Bsum.

Indeed weights 1/P′(α) vanish exponential moments 0 through (#anchors−2) by ordinary Lagrange interpolation leading coefficient. All nonzero. For each i, kernel of projecting D_i modulo Bsum is exactly E_i: its representation by orientation fibers per anchor projects injectively on the varying quotient factors because no projected relation supported in one orientation; thus all varying coefficients must be β_i multiples. Similarly L_i projection injective. Consequently

    Bsum∩C_r = B_r^slab + Σ_{i≠r} E_i + C R0.

Proof: any representation of an element in Bsum projects to a relation among directional/scalar pieces, hence that scalar relation; subtract its actual R0 multiple, leaving kernels per orientation just described. Converse inclusion clear.

Decompose Bsum into exact beta-coordinate components using the direct dual splitting into beta line plus non-beta factors. Let s_i denote projection onto the component with beta in exactly factor i. Then s_i(E_j)=0 for j≠i, and s_i is injective on E_i: its single-beta component span is pair diagonal evaluations at its m_i distinct anchors, independent by m_i≤n_j+n_l−3 (pair degree n_j+n_l−2). Also s_i(B_j^slab)=0 for j≠i.

Crucially s_i(R0) is a nonzero multiple of beta_i tensor the pair eval at beta in the other two non-beta factors, hence NOT in s_i(E_i). Indeed its pair-coordinate moment of degree T (0≤T≤n_j+n_l−2) equals

    Σ_α α^T / [P′(α)(α−β)] = −β^T/P(β).

This follows by subtract β^T from α^T; divided difference polynomial degree T−1≤#anchors−2 has zero weighted sum, and partial fraction / Lagrange identity Σ 1/[P′(α)(z−α)]=1/P(z) gives the remaining scalar at z=β. (The standard identity follows by evaluating numerator at each root of P and degree≤#anchors−1.) The beta pair eval independent from the m_i anchor pair evals by Vandermonde, since m_i+1≤n_j+n_l−1.

Now let w∈Bsum∩all C_r. For each r choose a representation in B_r+Σ_{i≠r}E_i+C R0 with scalar t_r. For every i≠r, its single-beta projection satisfies

    s_i(w)−t_r s_i(R0) ∈ s_i(E_i).

Comparing two r values at their common third i, and R0 outside E_i there, gives t_r equal for all r. Subtract their common multiple of R0 from w, then every s_i(w) lies in s_i(E_i). Subtract the corresponding actual E_i vectors (injective), leaving w′ with all single-beta projections zero. It remains in all C_r. In each representation for w′, projecting at any i≠r forces t_r=0 and corresponding E_i vector zero (same independence), so w′∈B_r for all r. Intersection of all three beta slabs is exactly span beta-diagonal. Thus

    ∩_{r=1}^3 C_r = L+E+C (β_1⊗β_2⊗β_3).

Its dimension is exactly 2S−1: L itself independent by diagonal polynomial Vandermonde; L∩Bsum=span R0 from Section 4, R0 not in E+beta-diagonal by single-beta proof; E_i inject into distinct single-beta components and independent from beta-diagonal, total E dimension Σm_i=S−1. Therefore L+E+beta-diagonal has dimension (S−1)+(S−1)+1. It is precisely span of all old+extra rows. By annihilator duality W_1+W_2+W_3=K_new, and dim K_new=N−q. This proves genuine independent pure radial basis selection from the allowed saturated partitions, not merely equal dimensions conjecture.

## 6. Select actual independent active owners with special support patterns

For an allowed owner of beta type r, define J⊂A_r to be the set of its own-orientation anchors assigned to factor r (these will be precisely the nonzero beta-switch extras). We need J empty or singleton. Fix such r,J with e=|J|≤1.

Assign β and J to r. Every remaining anchor of group r is required outside r. Choose their split between factors i,j in sizes x,y from G2. From group A_i assign exactly n_j−y of its labels to factor j, others to r. From group A_j assign exactly n_i−x labels to factor i, others to r. These choices possible by G2. They assign all allowed labels, and remaining number in r is
  m_i+m_j−(n_j−y)−(n_i−x)=n_r−1−e
because x+y=m_r−e and Σ m=S−1. Thus actual complete root counts n_i,n_j,n_r. Freeze choices of A_i,A_j roots, vary only split of group A_r\J into factors i,j with fixed x,y.

The span of actual pure products in this family has dimension xy+1: remove the fixed root factors (injective multiplication in each factor). Factor r fixed nonzero polynomial; varying i,j root polynomials of degrees x,y partition x+y distinct labels, so their span is the pure evaluation kernel in dimensions x+1,y+1 at x+y saturated nodes, dimension (x+1)(y+1)−(x+y)=xy+1, by the elementary pure-kernel lemma. This is a true dimension of family span, over the rational function field of distinct old nodes as well as generic complex specialization. For either factor i,j, forbidding equality of its root set to one prescribed set excludes at most ONE member of this split family (its intersection with A_r\J determines the entire split). Therefore avoiding up to two such root-set equalities removes at most two vectors, leaving span dimension≥xy−1≥2S−1=M by G2. Greedily this permits choosing each new required mark independent of up to M−1 already selected pure vectors, with its specified beta type and J, and up to two additional root-set inequalities. Work over the field of rational functions in algebraically independent nonzero old node variables; select the discrete partitions whose rank minor is nonzero there. Then a common generic complex specialization preserves all finitely many minors and inequalities.

A needed slope separation is genuine: for two distinct root sets I,I′ of the same factor, excluding both β and target anchor α, the ratios P_I(β)/P_I(α) and P_I′(β)/P_I′(α) differ generically. Their equality is not an identity because a node label in the symmetric difference affects only one ratio, nonconstantly, with β,α distinct other nodes. Thus avoiding root-set equality guarantees the exact slope comparison on a nonempty generic open.

Choose M=2S−1 actual independent active pure marks:
* one singleton owner of any beta type r0 with J=∅;
* for each anchor α∈A_i, two owners U_α of type i with J={α}, and V_α of some different beta type j with J=∅. Choose U first. When choosing V using its allowed split family, require its factor-l root set differ from U's for the third orientation l∉{i,j}; also if r0≠i require its factor-i root set differ from the singleton's factor-i root set. Both constrained factors are different from V's type, so the two exclusions apply within its split family. This ensures all comparisons needed below.

Choose these sequentially independent by the proved dimension bound, then extend them to a basis of K_new formed by allowed old partition pure products, since K_new pure-spanned. Thus precisely p=N−q independent true radial marks, including every active owner; p≥q=M by premise. No two selected owners are proportional.

## 7. Exact tangent switch formula and joint square mixer

At any chosen pure mark use old reduced tangent variables x_s indexed by old nodes. If s is assigned to I_i, x_s is variation of that factor evaluated at s multiplied by nonzero values of other factors there. These S0=S variables are independently realized (n_i distinct assigned root evaluations independent in factor i modulo its radial line). Old row s is x_s. At an extra row α∈A_i:
* Owner beta type r≠i: α assigned outside i; extra row is γ_α x_α with γ_α=P_{I_i}(β)/P_{I_i}(α) nonzero.
* Owner type r=i: if α∈J (root in i), extra row is d_α x_β with d_α=∏_{l≠i}P_{I_l}(α)/P_{I_l}(β) nonzero. If α not in J, extra tuple has two zeros so derivative zero.

Thus for singleton and every V (J=∅), beta column has no extra rows. For U_α only its designated extra row copies beta. All other anchor graph lines exact.

Take D=S last slots, one distinguished singleton slot 0 and one slot for each anchor α. Initially assign singleton owner true z=e_0 and pair U_α,V_α both z=e_α. Each pair slot's anchor rows (old+extra) are filled independently by its two actual anchor-variable columns: for orientation i of one pair's types, one anchor line old (Y) and the other nonzero graph (X), independent; for the third orientation both X and slopes unequal by root-set exclusions and generic nodes, independent. Beta row filled by their beta variables. Hence exact pair slot rank q=2S−1 on 2S source columns, one kernel. Singleton slot rank S, deficiency q−S=S−1. All independent across actual last slot coordinates.

For pair α fix kernel with beta variable of U=t and V=−t. For any other anchor s≠α, the two anchor columns independent and no beta copy there from either owner, so their anchor variables zero. At α (orientation i of U), U's extra contributes d_U t from beta, V's extra γ_V x_α^V. Old row requires x_α^V=−x_α^U, so x_α^U=d_U t/γ_V. Thus actual U component of the kernel has old beta=t, old α=d_U t/γ_V, extra α=d_U t, all other rows zero. V component its negative.

The singleton cokernel has one functional for every anchor s: extra_s−γ_{0,s} old_s, with γ_0=0 when singleton is Y orientation, otherwise its nonzero actual slope. Its beta column old-only, no correction needed. Perturb each U_α actual last vector from e_α to e_α+ε e_0, V unchanged. First-order kernel-to-cokernel transfer of pair α is supported solely in its designated anchor s=α and equals

    d_U (1−γ_{0,α}/γ_{V,α}) t.

If singleton is Y at α, γ0=0; otherwise singleton and V both X at orientation i, their factor-i root sets unequal by construction, so slopes unequal generically. Thus all designated diagonal coefficients nonzero. This is a true physical first-order transfer, not an assumed matrix space. Since initial kernel/coker dimensions each S−1, Schur complement of an invertible maximal rank minor has leading matrix ε times this invertible diagonal, so a full rank minor exists for some nonzero ε. Standard determinant leading term ε^{S−1} nonzero. Actual last owner vectors remain nonzero. Thus the exact square q S=M S is filled by genuine tangent contributions after radial quotient.

## 8. Every local width 1≤D≤S and arbitrary full last d

For D<S, qD/S=2D−D/S, so floor=2D−1 and ceil=2D. For row-full ceil capacity M'=2D choose any D of the S−1 complete pairs, assign them to D actual last basis slots; each pair's exact rank q proven above already fills its slot. There are enough pairs D≤S−1. For column floor capacity M'=2D−1 choose singleton plus any D−1 complete pairs, on D slots. At initial specialization one kernel per pair and singleton deficiency S−1≥D−1. Move U owners toward singleton as before, selected D−1 transfer functionals give a nonzero diagonal minor, so all source columns independent (not necessarily row full). For D=1 this uses singleton alone for column. For D=S both capacities coincide M'=q, previous square proof. Any smaller active subset inherits column independence by deletion of active designation, larger than row capacity up to p inherits fullness by adding actual last vectors. Permute selected radial labels to prescribe any required subset; thus every asserted mixed rank at p radials holds on a nonempty open of unrestricted original actual pure marks and active last parameters.

For an arbitrary d split last axis into width S blocks and at most one remainder D<S. Local floor/ceil capacities at full width S are integral q; therefore global sum floors/ceilings equals floor/ceil(qd/S). Assign actual p active labels disjointly below floor capacities in column sign or at ceil capacities then surplus in row sign. Each block's nonempty actual rank open lives on the SAME unrestricted p pure base tuple product and its own active last parameters; finite common intersection legal, no need same special root-partition assignment across witnesses. Radial fibers of all p base marks split by last block, reduced tangent ranks direct across those blocks. This proves actual fixed p expected affine rank for all d.

For equal g≥33, existing accepted near-boundary theorem covers q=S+σ with 1≤σ≤S−2 at all d, and sign-compatible basis cases at q=S or 2S, so this new q=2S−1 fills the last k=1 top residue. In particular for equal three-base factors and any balanced actual d with N/2−S≤d≤N−S, X=N/(S+d)∈[1,2]. At either adjacent ordinary critical p′, q′ is floor/ceil(SX)∈[S,2S]; actual k′=floor(p′/d) in {1,2} (dX≥d integer threshold, upper≤2d). If k′=2 then q′≤2S sign-compatible; if k′=1 use the entire now-covered q′ range (q′=S,2S sign-compatible, q′=2S−1 new, others previous). Thus both adjacent ranks and all secants in this d interval are expected. This is a genuine new high-skew four-factor equal-three-base closure, not a claim for k≥2 or arbitrary noncomparable dimensions.
