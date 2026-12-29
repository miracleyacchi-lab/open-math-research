# Genuine larger paired-aspect ray and exact uniform donor/receiver rank-reduction theorem

30 December 2026 JST. Standalone characteristic-zero partial central theorem. It proves a uniform exact full rank at some ranks below the naive aspect-ray scaling, with strict stated partner-capacity limits; it does NOT claim arbitrary critical ceiling or lower ranks. No fixed-width extrapolation.

## 1. Larger rational paired-aspect ray

Let k≥l≥1 be positive integers, u=k+l, n0=kl, U=l u, V=k u. Assume a≥n0+1 and a l/u is integral (equivalently a k/u integer too). For m paired blocks of widths U in B and V in C, the genuine generic tangent span is full at r0 m with r0=a n0.

In each paired block put a groups of n0 actual marks, with first factors a true A basis e_i (repeated within owner i), and each owner's n0 independent B and C vectors. Their B span Y_i dim n0, C span Z_i dim n0. For a diagonal block, its literal conormal row i lives in J_i⊗K_i, with J_i=Y_i^⊥ dim U−n0=l², K_i=Z_i^⊥ dim V−n0=k². This follows exactly from all own B and C arms. Every FOREIGN A-arm (other owner) imposes a scalar pure evaluation, total (a−1)n0≥(n0)^2=dim J_i⊗K_i. These generic actual projected pure pairs span: hold own factors fixed, foreign individual B,C vectors free; projected pure vectors span the full space, so the finite required rank is nonempty open. Generically own radial spans remain independent as separate rank opens. All owner rows simultaneously full by finite intersection. Thus each actual diagonal core is full.

For a cross block B_j⊗C_k (j≠k), the tangent contributions are exactly C arms of marks in block j plus B arms of marks in block k. To witness full rank, use source W=⊕ over A rows of J_i (ann Y_i) after quotient by its C arms. Choose each J_i coordinate l²-subspace of B with the same every-coordinate incidence count a l²/U=a l/u (e.g. assign consecutive cyclic coordinates across owner labels). In target choose each Z_i coordinate n0-subspace of C with every-coordinate incidence count a n0/V=a l/u. Relative A basis matrix X taken generic so every needed square submatrix nonzero. For each pair of B and C coordinate labels, source surviving owner rows and target contributing B-arm columns have exactly equal cardinality a l/u, and their literal coefficient matrix is the corresponding square minor of X. Hence actual cross span full. The analogous reverse role uses incidence a k/u also integral. Each cross full is a nonempty rank-open condition on actual owner-basis and B,C mark parameters, and so is every diagonal full. Finitely many such opens intersect on the common irreducible parameter space (no incompatible independent geometry assumed). All diagonal/cross blocks then fill the whole tensor, proving r0m generic full.

Strict comparison to expected critical ceiling:
    abc/(a+b+c−2)=r0 m − a n0(a−2)m / ((U+V)m+a−2).
Thus r0m exceeds actual dimensional ceiling by floor of the positive last fraction. Its limiting value is D∞=a(a−2)kl/(k+l)^2, so for large m the overshoot is K∞=ceil(D∞)−1, a constant of order a² at fixed aspect. This theorem alone does NOT prove the actual critical ceiling or generic rank.

## 2. Uniform K-mark reduction given one aggregate receiver seed and explicit partner capacity

Fix K≥1. Suppose for some L≥1 the aggregate receiver dimensions (a,L U,L V) have actual full tangent rank at r_R=a n0 L−K (this is a separate actual seed hypothesis). Let m≥L. The receiver has those true r_R marks; introduce K FICTITIOUS filler marks (x_ℓ,y_ℓ,z_ℓ) only as auxiliary coordinates for cross-rank analysis, never counted in the final tangent sum. Their aggregate count r_R+K is the scaling count of §1. Each added donor block (U,V) has a n0 actual marks in the repeated-A geometry of §1.

Choose an allocation of B-tilt and C-tilt partner marks among each donor owner i. There are s_i B partners and t_i C partners, disjoint, let M_i=s_i+t_i<n0. Each partner assigned one of the K filler labels in its direction. For counting require at most one B partner from same owner assigned to same filler (duplicate would not increase unperturbed source count), and analogous C. Conditions:

(i) For every owner i,
    (l²+s_i)(k²+t_i) ≤ (a−1)n0−Σ_{j≠i} M_j.
(ii) For each filler ℓ, the sum of n0−M_i over owners having a B partner assigned ℓ is at least V; and sum over owners having C partner assigned ℓ at least U.

Then full generic tangent span at rank r0 m−K for EVERY m≥L. This is a uniform actual rank-reduction theorem conditional on one receiver seed and simple integer allocation, not formatwise extrapolation.

### Why local donor geometry survives all tilt partners simultaneously

Drop A and C-arm generators of every B partner; drop A and B-arm generators of every C partner; retain all other donor arm generators. The remaining own row-i constraints force its conormal into (ann of retained C-arm B marks, dimension l²+s_i) ⊗ (ann of retained B-arm C marks, dimension k²+t_i). Exactly Σ_{j≠i}(n0−M_j) foreign A-arm scalar evaluations remain. By (i) they span this product dual generically: hold row i own data fixed, all remaining foreign actual pairs free. For each row this is a nonempty rank open on actual donor factors; all rows simultaneously full. Thus the donor has full diagonal tangent span EVEN with these indicated generators omitted. This is a literal stronger full-span witness, not an assumption that arbitrary tangent relations can be independently corrected.

By (ii), for each filler ℓ all unpartnered C marks z_u in owners assigned a B partner to ℓ span the donor C factor (dim V), on a nonempty rank open; similarly unpartnered B marks y_u in owners assigned C partners span donor B factor dim U. All these finite opens coexist with the previous reduced-core ranks and ordinary diagonal/cross rank conditions.

### Why all baseline cross conditions coexist with receiver seed

Use actual receiver seed geometry freely general on its true full-rank open (nonempty by hypothesis); fictitious filler factors otherwise free. For each donor/augmented-receiver cross, there is a nonempty full-rank open from §1: specialize the augmented receiver into L paired blocks at the §1 scaling count and choose their cross with donor full. This is a witness on the full ambient receiver+filler actual parameter space, so the open intersects the seed rank open, which need not itself be compatible with that specialization. Donor-donor cross full likewise §1. Strong reduced donor ranks and selected unpartnered spans also nonempty opens. Hence choose one actual set of receiver, filler and donor data meeting all requirements.

At the baseline, receiver own core full by its true seed; donor own cores full by reduced arms; donor-donor cross full. Between each donor and receiver, adding the K fictitious marks' corresponding cross-arm directions would make the cross block full. Exactly the following extra DIRECTIONS suffice (they need not be independent for the proof):
    in B_R×C_D: x_ℓ⊗y_ℓ⊗z for every z∈C_D,
    in B_D×C_R: x_ℓ⊗y⊗z_ℓ for every y∈B_D.
These are the only cross arms of the fictitious receiver marks; no fictitious tangent direction contributes to receiver own rank, already full. We now generate all those directions from true donor marks.

### Exact partner leakage, no regular cross correction unknown

First perturb every donor partner's A factor: if v of owner i assigned filler ℓ, set its A factor from x_i to x_i−ε x_ℓ, using common small nonzero ε. Leave all unpartnered A factors x_i. The stronger reduced donor rank and augmented cross-rank opens persist for sufficiently small ε. All retained donor generator columns still in own diagonal.

Next tilt each B partner v into receiver B by setting its B factor to y_v+η y_ℓ, leaving its C factor unchanged; each C partner v into receiver C by C factor z_v+η z_ℓ, leaving its B factor unchanged. All tilts simultaneous. ALL retained diagonal donor generators used above are invariant under η: a B partner only has its B-arm retained (depends on its A and C, no B), and a C partner only has its C-arm retained (depends on A and B, no C). Unpartnered marks not moved in B,C. Thus the reduced diagonal donor span remains the whole diagonal and unaffected by EVERY receiver tilt.

For B partner v assigned filler ℓ and ANY unpartnered u of its same owner, take actual B-arm at u in direction of the now-tilted y_v+η y_ℓ, minus actual C-arm at v in direction z_u. Their exact difference is
    ε x_ℓ⊗(y_v+η y_ℓ)⊗z_u
(since x_u−x_v=ε x_ℓ). Divide by nonzero ε; subtract the diagonal vector x_ℓ⊗y_v⊗z_u using the retained unaffected donor span; divide by nonzero η. This yields precisely x_ℓ⊗y_ℓ⊗z_u in the true perturbed tangent span. By (ii) these z_u span entire donor C, recovering every missing receiver C-arm direction in that cross block.

For a C partner v assigned ℓ, use the actual C-arm at unpartnered u in direction z_v+η z_ℓ, minus actual B-arm at v in direction y_u. Divide by ε, subtract the exact diagonal x_ℓ⊗y_u⊗z_v via unaffected donor span, divide by η. This yields exactly x_ℓ⊗y_u⊗z_ℓ. By (ii) selected y_u span donor B, recovering every missing receiver B-arm direction. These are literal normalized tangent column combinations, not independent normal replacements. True partner assignments disjoint, and unpartnered u unchanged; we never count the same partner as recovered multiple unrelated filler directions.

Finally take η→0 keeping sufficiently small actual ε fixed. All original true tangent columns are continuous and converge to baseline columns at perturbed A data; the normalized cross leakage directions just derived actually exist for every η≠0 and are fixed. The limiting span of these columns is the whole tensor: receiver own, donor diagonal, donor-donor cross already full, donor-receiver cross augmented to full by EXACT filler directions. A nonzero full rank minor persists for small actual nonzero η. Thus the true r0m−K tuple (no fillers among it) has full span for every m≥L, proving uniform reduction.

## 3. Concrete unconditional K=1 and exact capacity bottleneck

For n0≥2, let P_B=ceil(V/(n0−1)), P_C=ceil(U/(n0−1)), Mtot=P_B+P_C. Choose each partner in its own different owner, P_B B partners and P_C C partners, all assigned the single fictitious filler. Conditions (ii) then immediate. Sufficient for (i) are
    a≥Mtot,  (a−1)n0−Mtot ≥ n0²+k²
(using k≥l, so larger own row after B omission is n0²+k²).
For a receiver of L=1 with one mark removed, choose one owner with n0−1 true marks instead of n0. Its conormal row has dimensions (l²+1)(k²+1), others n0². The same true foreign-pure-evaluation argument gives full receiver seed if
    (a−1)n0≥(l²+1)(k²+1),   (a−1)n0−1≥n0².
Thus under these explicit inequalities and baseline a l/u integral, K=1 holds for EVERY m≥1, no format scan or seed gap. More general K satisfying the allocation and independent receiver seed has the proved uniform extension.

However condition (ii) forces genuine capacity
    K(U+V) ≤ Σ_i M_i(n0−M_i) ≤ a floor(n0²/4).
The critical ceiling overshoot tends a n0(a−2)/(U+V) up to the integer adjustment in §1. For large a with a≥n0+1, the conservative unpartnered allocation can cover at most approximately n0/[4(a−2)] of that leading overshoot. Thus this theorem usually does NOT remove the full O(a²) correction, and imposing additional inequalities (i) restricts further. It is a true uniform partial reduction, not an exact general critical ceiling proof.

Possible next improvement, not established: use generic donor relations rather than dropping every affected arm. A donor A-owner repeated-mark overlap B-arm/C-arm relation has zero first-order pure B/C tilt in cross quotient (radial donor direction), so arbitrary partner reuse is not automatically valid; the true A perturb + retained-span correction above avoids that obstruction. More aggressive joint correction must control the regular extra cross terms from omitted donor arms, or use different donor geometry. If allowing even tilted marks u as partners in relations, y_u/z_u tilts introduce higher-order mixed-receiver vectors; also A-amplitude differences must respect specific filler A directions. The naive count replacing n0−M_i by n0−1 and multiplying never proves rank. A complete critical reduction requires new arguments.
