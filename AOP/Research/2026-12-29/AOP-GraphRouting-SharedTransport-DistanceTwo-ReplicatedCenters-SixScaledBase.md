# Shared transport tags, replicated centers, and distance-two channels

30 December 2026 JST. Exact constructive strengthening of AOP-PureCoordinateGraphRouting-WeightedChannels-AllResidues.md, for independent review. Reuses its actual pure graph quotient proof (Section 5) and global last-axis split (Section 6). It removes the distinct-terminal tag capacity, replaces distance-three address codes by distance-two in the intermediate region, and permits constant replication of center address codes. The resulting arbitrary-last-dimension theorem needs only SIX comparable scaled base axes rather than nine. No generic arbitrary linear quotient, high-degree equation-free argument, or nonphysical mark substitution is used.

## 1. Actual local setting and capacities

Use the same base V, N, S, p=N−q, q≥S, and M≤p active owners. Split base factors into exactly three tag axes of dimensions t_1,t_2,t_3, and address set with r≥1 remaining factors. Write A=sum(address dimensions−1), T=sum(t_i−1), so S=A+T. Choose integer g≥1 and reserve g distinct coordinate values in each tag axis, identified by group labels s=1,…,g. Group s uses the tag triple (s,s,s). Choose n0≥1 common unreserved coordinate values per tag axis (possible n0≤min_i(t_i−g)), identified with Z/n0. Fix integer K with

    1≤K≤n0,       q≤K n0².

For local tag routing below put Pmax=g max(1,T) and

    C=5+ceil(1200 Pmax/n0).

Assume the explicit purely numerical routing room

    n0 ≥ 100(C+gK+K+10).                         (R)

Choose one actual address code that has at least ceil(M/g) distinct grid addresses, of mutual distance at least two, or at least three when required below. Replicate this code at the g group tag triples and choose M distinct actual center vertices from its replicas (any subsets). Every center is a coordinate pure radial mark. A sufficient address-code capacity for distance e∈{2,3} is ceil(P_A/B_{e−1}), where P_A=prod address dimensions, B1=1+A and B2=1+A+sum_{i<j address}(a_i−1)(a_j−1), obtained by the elementary greedy Hamming ball deletion. There is no forbidden address value and no hub capacity.

If the address code has distance at least three, the M full base Hamming stars are disjoint (within group by address distance, between groups by tag distance three). The earlier cyclic channel assignment works immediately. If the address code has only distance at least two, tag arms are still private physical vertices, and an address-arm physical vertex may be shared by at most r centers, all in its own group. In this case use the balanced assignment conditions in Section 2.

Each actual owner has exactly S tangent terminal labels, the Hamming-distance-one vertices. A shared address-arm vertex is one physical vertex with multiple owner labels, always at a noncenter address; it must be assigned to one channel consistently for all its owners. Tag-arm vertices are all at code addresses, private, because tag triples differ in three coordinates at a common address and no other selected center address lies one coordinate away. These assertions follow directly from distance≥2; at a fixed noncenter address and group, at most one center can differ from it in each given address factor (two such centers would be distance one). No tangent terminal is an active center.

The local claim: whenever a balanced assignment to q channels with distinct channel labels within each owner and equal channel on any shared address-arm vertex is available, the routing gates above give p independent actual pure radial marks including the M active coordinate centers, such that the physical reduced tangent system realizes exactly that channel assignment. Thus for any D and full-spark actual last vectors the mixed rank is min(ND,pD+MS). All rank openness and label-permutation consequences are the same as in the earlier graph source.

## 2. Balanced assignment with shared address-arm vertices

Prescribe channel loads ℓ_j∈{Lmin,Lmax} where Lmin=floor(MS/q), Lmax=ceil(MS/q), with sum exactly MS (if equal use that value). Assume

    Lmin≥r,
    q > rA + MA/(Lmin−r+1),
    MT ≥ Lmax S.                                 (B)

Process all distinct physical address-arm vertices in any order. For a vertex incident to a≤r owners, choose a channel not yet used by any of these owners, with at least a remaining load units. At most rA channels are forbidden by prior owner incidence (each owner has at most A address-arm labels total). A channel without room a has current load at least Lmin−r+1. At any time total load assigned is at most MA, so at most MA/(Lmin−r+1) channels are forbidden for capacity. The strict bound (B) leaves an available channel. Assign this vertex and all its labels there. This ensures no repeated owner within any channel and no capacity overshoot.

Let c_j be the load used by address arms in channel j. The remaining target is r_j=ℓ_j−c_j≥0, summing to MT. Each owner has its T private tag-arm labels still unassigned. Form a finite bipartite flow network from owners to channels with edge capacity one whenever that owner has not used the channel in an address arm. Each owner needs T units, channel j needs r_j units. The exact mincut / capacitated Hall criterion is that for every subset U of u owners,

    sum_j min(r_j, u−c_j(U)) ≥ uT,

where c_j(U) is the number of those U already in channel j. Indeed for a cut with U on the source side, minimize its outgoing contributions across each channel by choosing either the channel on the source side (cost r_j) or on sink side (cost number of available edges from U); source-owner edges of other owners supply the complementary (M−u)T. Integral maxflow gives a 0/1 edge assignment.

If u≥Lmax then u−c_j(U)≥u−c_j≥ℓ_j−c_j=r_j, so the sum is MT≥uT. For 0<u<Lmax, each term satisfies

    min(r_j,u−c_j(U)) ≥ min(r_j,u)−c_j(U)
                       ≥ u r_j/Lmax − c_j(U).

Sum and use sum_j c_j(U)=uA (all address labels assigned, each owner distinct), obtaining ≥u MT/Lmax−uA≥uT by (B). u=0 trivial. Thus the integral assignment exists. Assign its T chosen channels bijectively to each owner's actual private tag arms. All physical shared vertices respect one channel, every owner uses S different channels, and total loads are balanced.

For distance-three codes no conditions (B) are needed; all vertices private, and the earlier cyclic assignment directly has these properties.

## 3. One distinct transport tag per channel, with bounded line congestion

In the actual tag grid, take K cyclic Latin layers of triples

    (x,y,x+y+ell mod n0),     x,y∈Z/n0, ell=0,…,K−1,

using the common unreserved coordinate alphabets. These layers are disjoint and each coordinate line (two coordinates fixed, one free) contains at most K such triples, since any two determine the third uniquely on each layer. Restrict to any q triples and assign one distinct full unreserved transport tag to each channel. A transport tag may therefore be reused by all terminals of its own channel; different channels use disjoint tags. Denote the set of q tags by Transport.

At a fixed address, if it is a code address there are at most g actual group centers, each with T private tag arms, and no address terminals there (distance≥2). Local terminal sources are triples of the form (v,s,s), with varying position i, group s, and v≠s. If address is not a code address, sources are at most g group triples (s,s,s), each representing one distinct address-arm physical vertex (possibly shared by owners). Thus there are at most Pmax local sources at any address. Each target transport tag occurs with multiplicity at most g among local sources: at code address at most one for each owner group, since each owner uses a channel only once; at a noncode address at most g sources in total. Local sources at a code address are distinct by mutually distance-three group centers; sources at noncode address distinct group triples. None is a transport tag.

We now explicitly route these local sources in their fixed tag grid to the assigned transport tags. Temp vertices must be disjoint between all routed local sources at this address, must avoid every original local source, and must avoid all Transport tags. Only final endpoints may coincide, which implies the same channel. Actual center tag triples must not occur in local paths either.

Fix cyclic order on the three tag axes. For tag-arm source (v,s,s) choose i its varying position, j the cyclic next, l the last; for an address-arm source (s,s,s) at a noncode address use i=1,j=2,l=3,v=s. Write the target transport tag in these positions as (a,b,c), all unreserved. Choose temporary x in the common unreserved alphabet of axis j and y in that of axis l. Use path

    (v,s,s) → (v,x,s) → (v,x,y) → (a,x,y) → (a,b,y) → (a,b,c).

If v=a, skip the redundant third vertex (v,x,y)→(a,x,y). Require x≠b and y≠c. All edges change one actual coordinate. Each path has at most four temp vertices. No candidate temp is an original source or an actual center: the first has one unreserved x and, at a code address, its two possibly reserved fixed coordinates v and s are distinct (v≠s); so it cannot have two equal reserved coordinates of a tag-arm source. If v unreserved, it has two unreserved coordinates already. Later temps have at least two unreserved coordinates. At noncode address the original sources are all-reserved triples only. Actual active centers all-reserved at code addresses. Thus all avoidance of previous source or center vertices is automatic.

Here are the exact greedy choice and congestion bounds, allowing arbitrary distinct or repeated channel targets subject only to multiplicity≤g.

For each coordinate line keep its regular occupation count: number of previously chosen temp vertices incident to that line, except the following designated (forced-line) incidences. The first temp (v,x,s) designates its line with fixed pair (v,s), varying j. The penultimate temp (a,b,y) designates its line with fixed target pair (a,b), varying l. Each other incidence of every new temp is regular. For any one line there can be at most one designated first-temp incidence at this local address: its variable axis j determines cyclic i,l, and its two fixed coordinates specify the group s and varying value v, hence the unique local source (at noncode address the fixed orientation and group specify the source). For any line there can be at most gK designated penultimate incidences, since each targets one of ≤K transport tags on that line and each such target occurs at most g times locally. Consequently if all regular line counts≤C, the total prior temp occupancy on every line is ≤C+1+gK.

Maintain regular line counts≤C by rejecting any selected new regular line whose current count is >C−4. At most four new temps will be inserted, so no allowed regular line exceeds C after this path. Initially zero. The total regular incidences of previous paths is ≤12Pmax, hence the number of saturated lines (current count>C−4) is at most

    12Pmax/(C−4) ≤ n0/100,

since C=5+ceil(1200Pmax/n0). This counts lines of all three orientations together, so in particular bounds the number forbidden in each variable family. In every line family below, varying the candidate scalar gives distinct coordinate lines, so at most n0/100 candidates are rejected per saturated-line condition.

Choose x first, checking regular lines of the first temp other than its designated line, and the regular fixed-(v,x) and fixed-(a,x) lines of later temps. There are at most three distinct variable line conditions: fixed coordinate pair (v,x), (x,s), (a,x). Also reject x making first temp previously occupied on its fixed line (v,s), at most C+1+gK candidates; the first temp automatically avoids Transport because s reserved. Reject x=b. Thus at most 3 n0/100+C+gK+2 candidates are excluded; (R) ensures some x in its n0 allowed values.

Then choose y, checking all remaining variable regular lines for second, third, and penultimate temp. They are at most four families: fixed pairs (v,y),(a,y),(x,y),(b,y), with coordinate positions interpreted as above. Fixed-pair (v,x),(a,x) regular lines were already checked. Penultimate fixed (a,b) is its designated line, not a regular condition. Reject any y making second, third, or penultimate temp equal a prior temp or an actual Transport tag: each lies on a fixed coordinate line (v,x), (a,x), or (a,b), and each such line has ≤C+1+gK prior temp vertices and ≤K transport tags. Reject y=c. Thus at most

    4 n0/100 + 3(C+1+gK+K)+1

values are excluded; (R) again leaves an allowed y. The new path temps are distinct internally after skipping v=a, because x,y unreserved, x≠b,y≠c, and the fixed s is reserved. All new regular incidences have passed the threshold, so counts remain ≤C. New forced incidences obey the independent total bounds 1+gK. Repeat until every local source is connected to its own designated tag.

For a fully explicit inequality in both choices, let Z=C+gK+K+10, n0≥100Z. The first excluded bound is <.03 n0+Z≤.04 n0; the latter is <.04 n0+3Z≤.07 n0. This leaves ample integer choices. The use of n0 allowed values is independent of other actual coordinate values used by sources. All arguments concern exact Hamming edges, no approximate generic segment.

## 4. Global transport with no hub capacity

Repeat the local construction independently at each address, with the same global Transport set and channel assignment. Its temp vertices avoid Transport everywhere; distinct addresses give disjoint local cells. Now for every channel choose one fixed common target address (the same address can be used for every channel). From each local endpoint of that channel, transport in the address coordinates to this common address, holding its unique assigned transport tag constant. The address grid is connected, and no restriction on its route is necessary. Distinct channels have distinct fixed tags, so these transports are disjoint. They cannot hit any local temp or source (those avoid Transport), and they hit local endpoints only of their own channel. All transports of the same channel can meet, and reach the channel vertex at the common address. If a channel has no terminals, retain that vertex. Consequently exactly q nonempty connected disjoint graph vertex sets arise, one per channel. Every active center is outside, and all tangent terminal labels are in their assigned set. This includes shared address-arm cells consistently.

Use the exact actual pure quotient construction of the earlier graph theorem: retain these channel sets, choose a spanning tree of each, take every omitted coordinate vertex as actual pure radial mark, and every tree difference e_u−e_v as actual nonzero pure radial mark (Hamming edge). There are exactly p=N−q independent radial marks. Each quotient channel is a single basis vector; every actual owner has S distinct channel vectors as its reduced tangent arms. Full-spark actual last vectors give rank min(qD,MS) on the quotient by balanced loads, as proved in the earlier source. Thus the strengthened local theorem is established. No arbitrary coefficients besides actual tree differences and actual last vectors are needed.

## 5. Uniform all-d theorem with at least SIX scaled base factors

Fix at least six scaled base dimensions a_i=w_i n with fixed positive integral ratios w_i; allow any finite additional fixed factor dims≥2. Choose exactly three scaled factors as the tag axes and all other axes as address. Thus at least three scaled address axes. Write S=Θ(n), N=Θ(n^ell) with ell≥6, and tag tangent fraction T/S tends to a strictly positive constant (A/S<1). Choose a fixed 0<τ≤1 such that T≥τ S for all sufficiently large n.

Consider any true last dimension d≥3, allowed to depend arbitrarily on n, in the balanced range d≤N−S. At either true adjacent critical p, q=N−p≥S. If X=N/(S+d)≥3S/2, the prior high-occupancy arithmetic gate applies uniformly for all large n: G grows with d and G≥2N/[(S+1)(S+3)]≫S. Thus it suffices the low case X<3S/2, in which q≤3S²/2+1=O(n²) and p=N−q≫q.

Split last dimension into full widths S and at most one remainder D<S as in the earlier graph source. To prove the actual local column or row capacities, for each block of width 1≤D≤S take M=floor(qD/S) or M=ceil(qD/S), respectively, so 1≤M≤q≤p. The true average channel load MS/q differs from integer D by <1 unless exact, since q≥S. Hence Lmin≥D−1 and Lmax≤D+1. We show the new local theorem for both capacities uniformly over every q,D, then a smaller column owner count is obtained by removing some active tangent designations at the same p actual radial tuple (column independence persists). The row sign uses its ceil capacity and can append any surplus actual active labels globally.

Choose fixed constants D0≥max(2r,4r/τ)+2 and Q0≥max(4(r+1)/τ,4/τ)+2. Here r is total address count, fixed throughout the scaled family.

* If D<D0 OR q<Q0 S, then M=O(n) uniformly: in the former case M≤qD0/S+1=O(S), in the latter M≤q=O(S). Use a distance-three address code. Its greedy capacity is Ω(n) (at least three scaled address factors, radius-two balls O(n²)). Replication by a sufficiently large fixed integer g supplies at least M centers, uniformly in n,q,D. All terminal vertices are distinct across owners, so use the cyclic balanced assignment, no condition (B).
* Otherwise D≥D0 and q≥Q0 S. Use distance-two address code, whose greedy capacity is Ω(n²) (radius-one balls O(n)). Replication by a sufficiently large fixed g supports every M≤q=O(n²). The exact conditions (B) hold as follows. Lmin≥D−1≥r. With M≤qD/S+1 and A≤(1−τ)S,

      MA/(Lmin−r+1) ≤ MA/(D−r)
         ≤ q (1−τ) D/(D−r) + A/(D−r)
         ≤ q(1−3τ/4)+S,

  since r/D≤τ/4, (1−τ)/(1−τ/4)≤1−3τ/4, and D−r≥1. Add rA≤rS and use q≥Q0 S>4(r+1)S/τ to get strictly <q. Finally

      MT ≥ (qD/S−1)T ≥ τ qD−T ≥4 S D−S ≥ (D+1)S ≥ Lmax S.

  Thus the balanced assignment proof applies to every such actual local capacity.

Choose g once, sufficiently large for both code estimates. This is possible because all constants depend only on the fixed ratios and fixed factor list: a greedy address distance-three capacity ≥c3 n and distance-two capacity ≥c2 n² for fixed positive c2,c3 at all large n, while the stated M bounds have fixed constants. No g growth with d,q,D,n is needed. It may replicate the same actual address code across groups s, giving distinct actual center triples. All actual tag dimensions tend linearly to infinity, so g reserved values fit for all large n.

Let n0=min_i(t_i−g) across tag axes. Then n0=Θ(n); since q=O(n²) uniformly, choose a single fixed integer K with K n0²≥q for all large n in this low case. Also K≤n0 eventually. Pmax=g max(1,T)=O(n), so the routing cap C=5+ceil(1200Pmax/n0) is bounded by a fixed constant. Consequently n0≥100(C+gK+K+10) uniformly for all sufficiently large n. This checks every literal graph routing gate.

We have now proved every local floor/ceil capacity on the same actual p-radial problem, for any block width D≤S; common finite rank opens allow independently chosen local witnesses as in the earlier graph global proof. Full-width capacities are integers q, with just one possible fractional remainder block. Thus both true signed global critical ranks follow for every d in the balanced range, uniformly for large n. Subset and span extension give every secant rank. This proves all expected balanced ranks of a genuinely arbitrary last dimension over any fixed-aspect family of at least six other scaled axes, with arbitrary extra fixed small factors, even when d grows much faster or slower than n. For d=2 the prior accepted at-least-four-scaled fixed-aspect-plus-fixed-axes theorem can be used separately; no d=2 high-occupancy claim from this source. Unbalanced d>N−S is not asserted expected and requires the known separate formulas.

The proof does not yet remove the six scaled-base-axis threshold. With fewer scaled address factors, distance-two replicated code capacity may grow too slowly to handle M=Θ(n²) unless the number of tag groups grows; the present local congestion proof would then need new quantitative room. No general proof for that residual is claimed.
