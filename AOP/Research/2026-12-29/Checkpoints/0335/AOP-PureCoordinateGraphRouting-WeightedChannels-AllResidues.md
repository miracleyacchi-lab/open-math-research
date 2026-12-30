# Actual pure graph routing builds arbitrary weighted tangent channels

30 December 2026 JST. Exact constructive theorem for independent review. It removes the primitive denominator / high-degree projection obstruction of AOP-LowK-EquationFreeInnerProjection-LocalMixedBlocks.md in a new explicit physical capacity region. All quotient relations below are actual pure rank-one vectors. No arbitrary linear quotient is substituted as a physical tensor.

## 1. Local mixed theorem and literal capacities

Base V=⊗_{i=1}^m C^{a_i}, a_i≥2, N=prod a_i, S=sum(a_i−1). Fix arbitrary integers q,p=N−q, M with S≤q<N, 0≤M≤p. We want p independent actual pure radial marks, of which exactly M selected labels are active tangent owners. Split base factor axes into address set A with at least three axes and tag set T with t=|T|≥3 (each factor is in exactly one set). Fix a reserved coordinate value R in one address axis a*=a_{i*}. Give the other coordinates ordinary distinct labels, tag zero distinguished. In the address grid that excludes value R in axis i*, let its sizes be b_{i*}=a*−1 and b_i=a_i for other address axes. Require:

1. There exist M address centers with mutual Hamming distance≥3 in this reduced grid. A sufficient explicit greedy condition is
       M ≤ ceil( [prod_{i∈A} b_i] / B2 ),
       B2=1+sum_{i∈A}(b_i−1)+sum_{i<j∈A}(b_i−1)(b_j−1).
   Indeed greedy removal of all radius≤2 balls (each size B2) leaves that many centers. Any actual distance≥3 code can be used instead.
2. Hub capacity: prod_{i∈A\{i*}} a_i ≥ q+M.
3. Let c_i=a_i−1 for tag axes; nonzero tag tuples have c=prod_{i∈T} c_i possibilities. Require
       c ≥ M S,
       min_{i∈T} prod_{j∈T\{i}} c_j ≥ t M.        (H)

Then for EVERY actual last subspace dimension D≥1 there are p independent actual pure radial marks in V and M active marks among them whose reduced tangent spaces U_j in Q=V/(radial span) have dimension S, and actual nonzero z_j∈C^D satisfying

       dim ∑_{j=1}^M U_j⊗z_j = min(q D, M S).

Thus the full mixed span with all p radial fibers tensor C^D and these active tangent contributions has precisely min(ND,pD+MS). This construction works for all D, no degree or gcd assumption. Generic nondefect for this specified mixed problem follows by nonzero minors on its irreducible actual point/last-vector parameter product. The case M=0 is immediate by independent coordinate radials and can be included without routing.

## 2. Centers, terminals, and channel targets

The M active actual pure marks are coordinate basis tensors with address equal to selected centers and all tag coordinates zero. Each actual affine tangent at such a mark is spanned by its center and its S distinct Hamming-distance-one coordinate neighbors (terminals). Distance≥3 of the address centers implies their full base Hamming stars disjoint: address arms have unique noncenter addresses in disjoint address stars, and tag arms use their own center address. A terminal is either an address arm (address changed in one axis, tag all zero), or a tag arm (address center, one nonzero tag coordinate). There are exactly M S distinct terminals, none an active center.

Choose q distinct hub addresses in the slice of the address grid where coordinate i*=R, avoiding every address center and its address star. Centers are not in this slice; precisely one address neighbor per center enters the slice (change i* to R), and these M addresses are distinct. Gate 2 ensures q hubs, also avoiding all other terminal addresses. Index hubs by q desired quotient channels.

Assign the S terminals of each active owner to S distinct channels, with balanced channel loads: number terminals globally in each channel differs by at most 1. Explicitly number owners j=0,…,M−1 and their terminals h=0,…,S−1, assign channel (j S+h) mod q. Since q≥S, this is injective within each owner.

## 3. Global distinct transport tags by Hall's theorem

For a tag-arm terminal varying in tag axis i with specified nonzero value v, require its final transport tag to have that coordinate equal to v; all other coordinates must also be nonzero. For every fixed slab (i,v), exactly M terminal requests have this restriction, one per center. Its available set of transport tags has cardinality prod_{j∈T\{i}} c_j≥tM. In any subset of these requests, if s different slabs occur, their available-set union has cardinality at least the sum of s slab cardinalities divided by t, because every full tag belongs to at most t chosen slabs (one per tag axis). Hence that union has size at least sM, at least the number of requests. Hall's finite matching theorem assigns globally distinct full nonzero tags to all tag-arm terminals. Now assign globally distinct remaining tags to all address-arm terminals, possible since the total capacity c≥M S. Every terminal therefore has a distinct final full tag matching the relevant prescribed arm coordinate. No address arms have tag constraints.

## 4. Disjoint physical paths from terminals to hubs

Regard the original tensor coordinate grid as Hamming graph vertices, with edges differing in exactly one factor coordinate.

Local paths first hold address fixed and move tags to the assigned final transport tag. For an address arm, add the nonzero tag coordinates in any fixed order (from all-zero tag), giving one path in that address. Such addresses are unique across address arms and are not centers. For a tag arm at its center address, its original tag coordinate i already matches the target final tag. Fix a cyclic order on the t tag axes, starting at i successively add the remaining nonzero coordinates in that cyclic order. Every proper nonempty support occurring in this path is a cyclic interval with uniquely determined start (t≥3, length 1 through t−1); paths starting at different axes therefore have different supports at all proper weights. Within a fixed start axis, the initial nonzero value is distinct among these arms at a center, so their intermediate vertices are distinct. Final full tags are globally distinct. These local paths are disjoint and avoid all active centers: at center addresses they begin with weight1 and never return to weight0. At address-arm addresses they cannot meet any other local path.

Transport next keeps the assigned full nonzero tag constant. At a terminal's final local address, if address coordinate i*=R then first change i* to any nonreserved value; its starting address was not a hub. Now change all other address coordinates as needed to match its assigned hub, keeping i* nonreserved. Finally set i*=R, reaching that hub. Along this path no other hub is visited: only the initial nonhub starting address (if in the reserved layer) and the final assigned hub could lie in the reserved layer. Other transport paths have globally distinct full tags, so are disjoint. A transport path cannot meet another local path: local proper stages have a zero tag coordinate, and their global full tags at the last stage are distinct from this terminal's tag.

Finally for each channel, at its single hub address merge all its assigned transport endpoints (at possibly many distinct full tags) into a connected graph via arbitrary Hamming paths in the tag coordinates. The tag grid is connected. Different hubs have distinct fixed addresses, so merges for different channels are disjoint. No transport for another channel visits this address; no local path occurs at any hub address. If a channel has no terminals, simply retain one vertex at its hub. The resulting graph has q pairwise disjoint nonempty connected vertex sets, one per channel, and its set of vertices contains every terminal, assigned to the desired channel. No active center belongs to any of these vertex sets. Adjacencies between distinct sets do not matter: no such cross edges are used. Within each connected set choose any spanning tree of its actual Hamming edges.

## 5. Exactly the true pure radial quotient, no arbitrary marked vector

For every coordinate vertex outside the graph sets, use that actual coordinate pure tensor as a radial mark. This includes all M active centers (distinct). For every tree edge connecting vertices u and v within a channel set, use the actual vector e_u−e_v as another radial mark. Because u and v differ in exactly one actual factor coordinate, e_u−e_v is the genuine nonzero pure product with that factor equal to the difference of its two basis vectors, all other factors fixed. Hence every radial mark is physical.

The radial vectors are independent: outside graph sets they are disjoint coordinate basis vectors. In a graph set of size n_j its tree differences span the (n_j−1)-dimensional subspace of coordinate coefficient-sum zero, by the elementary tree edge independence (leaf elimination, or any rooted path basis). Distinct sets have disjoint coordinates. Thus the total number and rank of radial marks are

       N−sum n_j + sum(n_j−1) = N−q=p.

The quotient Q has one basis vector per channel, and every coordinate vertex retained in a channel maps to that same nonzero basis vector since tree differences vanish. Outside coordinate vertices map to zero. In particular each actual active center is zero there, and each of its tangent arms is exactly its assigned channel vector. The channel assignment is injective within an owner, so its reduced tangent rank is S. The only physical coefficient on each retained arm is 1; we do not need arbitrary scalar changes in the quotient.

Choose actual last vectors z_j full spark in C^D, for example Vandermonde vectors (1,λ_j,…,λ_j^(D−1)) with distinct complex λ_j; any at most D are independent (for larger sets they span C^D). In each channel the reduced span contains precisely its coordinate vector tensored with the z_j of the owners assigned to it, with no repeated owner. Its rank is min(D,load). As loads differ by at most 1, their total rank is min(qD,MS): if MS≤qD all loads≤D; if MS≥qD all loads≥D. The true quotient rank plus the pD radial rank is min(ND,pD+MS) as claimed. All marks are genuine nonzero products; no rank of an abstract unrelated quotient is counted.

## 6. Global all-remainder ordinary theorem from the local graph construction

At either actual ordinary critical r=p, let q=N−p, and assume q≥S. If the capacities above hold with M=q, they hold for all smaller active sets M′≤q (the condition M≤p may instead be checked per actual M′). It is enough in particular to use the uniform bound M=q≤p. Then for every last dimension d, the ordinary secant of p actual points of base×last has expected rank, as follows.

Partition the true last dimension into blocks of width S and one final width D′<S if needed (or one block d if d<S). In a block of width D, local capacity for column/full-source independence is floor(qD/S), and the number needed for full ambient quotient span is ceil(qD/S). Both are ≤q. For full width S these numbers are exactly q. Consequently the sum of floors across blocks equals floor(qd/S), and the sum of ceilings equals ceil(qd/S), since only the last block can give a fractional quotient.

If pS≤qd, then p≤floor(qd/S); distribute the actual p active labels between blocks with at most each floor capacity, possible by integer filling. The local graph proof gives all those genuine active reduced tangent sums independent on each block, using p radial marks. For each given block and actual label set, it provides a nonempty open rank condition on the same physical base tuple of p pure points and that block's last-vector parameters (simply permute labels; arbitrary remaining labels are radial). These finitely many nonempty opens meet on the irreducible product of the common actual base marks and last vector parameters; there is no assertion that the specialized graph marks themselves coincide across blocks. Every owner has its true nonzero last vector supported in its chosen block. The radial span tensor full last space splits across the blocks, and reduced block sums are direct, so full ordinary affine tangent independence.

If pS≥qd, then p≥ceil(qd/S). Allocate only the needed ceil capacity labels per block first; these are disjoint subsets of the actual p radial labels. Apply the same common-open reasoning to fill each block completely after quotient by all p radial marks, giving full ambient tensor span. Assign any remaining true active owners arbitrary nonzero last vectors, which only adds tangent columns. Their radial marks were already included in the common p radial span. Thus full rank for the superabundant sign, including perfect equality. If d=1 etc., the same one-block argument works whenever graph capacities and q≥S hold, though our subsequent broad family uses d≥3.

One may alternatively split into blocks of width S/gcd(S,q) and one remainder; their full capacities q/gcd(S,q) reduce the required maximum M. The uniform q criterion is deliberately simple. In all cases this is a physical proof of all residue classes in the eligible shape, not merely finite-field evidence or approximate degrees.

## 7. Arbitrarily changing last dimension with at least nine comparable scaled base axes

Fix at least nine base factor ratios w_i>0 integral, scaling those dims by integer n: a_i=w_i n. Arbitrary additional fixed factors with dimensions≥2 may be included. Take at least five of the scaled axes as address axes and four scaled axes as tag axes; all remaining actual axes can be put in the address set. Then S=Θ(n), N=Θ(n^ell) with ell≥9 scaled axes (fixed other factors only constant multipliers). The actual last dimension d≥3 can depend ARBITRARILY on n; require the balanced range d≤N−S.

At either adjacent true critical p∈{floor(Nd/(S+d)),ceil(Nd/(S+d))}, q=N−p≥S exactly: Nd/(S+d)≤N−S because d≤N−S, and N−S is integer.

If X=N/(S+d)≥3S/2, the previously proved three-halves high-occupancy gate applies for all sufficiently large n, uniformly in d≥3. Indeed G=N(d−1)/[(S+1)(S+d)] is increasing with d and ≥2N/[(S+1)(S+3)]≫S, so G≥S+3+1/d simultaneously. This is the actual grouped double-occupancy theorem, not a low-k claim.

If X<3S/2, then q≤S X+1<3S²/2+1=O(n²). Also p=N−q≫q, so M=q≤p for n large. The uniform graph capacities hold:
* Choose the reserved coordinate in one scaled address factor. The reduced address grid product is Ω(n^5), radius-two ball cardinality O(n²), hence its greedy distance-three code capacity Ω(n³) exceeds M=O(n²), uniformly. Additional fixed address axes do not change the bounds; more scaled address axes only help.
* Hub slice product Ω(n^4) exceeds q+M.
* Four scaled tag axes have nonzero tag product Ω(n^4) versus M S=O(n³), with every three-factor slab size Ω(n³) exceeding tM=O(n²).

Therefore both adjacent critical ranks follow by the exact graph split, all d in this balanced range uniformly for sufficiently large n. All smaller/larger secants then follow by subset/span extension. The resulting family allows the last axis to grow arbitrarily faster or slower than the fixed-aspect scaled base, up to the balanced boundary; this is not restricted to a fixed positive aspect ray for the full format. The arbitrary extra fixed small axes cause no obstruction. The theorem only asserts expected balanced ranks; unbalanced formulas outside d≤N−S require the known separate classification.

For seven scaled base axes (four address, three tag), the same route gives all low-k q=o(n²): greedy capacity Ω(n²), slab Ω(n²), tag product Ω(n³) versus qS=o(n³), hubs Ω(n³). More generally q≤c n² for a sufficiently small explicit positive constant from the three capacities. This still leaves a constant-factor intermediate band before q≈3S²/2; no claim of all d for only these seven scaled base axes is made by the present source.
