# Four scaled base axes: sparse shared stars and high-throughput actual graph routing

30 December 2026 JST. Exact new construction for independent review. Uses the previously proved actual pure coordinate graph quotient AOP-PureCoordinateGraphRouting-WeightedChannels-AllResidues.md, the local shared-tag path template of AOP-GraphRouting-SharedTransport-DistanceTwo-ReplicatedCenters-SixScaledBase.md, and the equitable bipartite coloring argument of AOP-GraphRouting-VaryingReservedCenters-EquitableChannels-FiveScaledBase.md. It reduces the arbitrary-last-dimension theorem to FOUR comparable scaled base axes, allowing arbitrary additional fixed small factors. The two new steps are controlled sparse shared tangent vertices with exact weighted channel balancing, and per-coordinate-plane (not total-volume) congestion bounds allowing O(n²) local terminal paths in a three-dimensional tag grid. All quotient marks remain genuine nonzero pure C-tensors.

## 1. Physical center code on one address and three tag axes

Choose four actual base factor axes: one designated address coordinate x_0 and three tags x_1,x_2,x_3. Any other base factors are extra address axes; centers have fixed coordinate value in each extra factor but their full actual tangent arms are included. Let F_b with b≥4 be a finite field fitting as coordinate labels in these four chosen axes; reserve its b values in each tag axis. Leave a common unreserved alphabet of size n0≥1 in each tag axis.

Choose four distinct c_0,c_1,c_2,c_3∈F_b. Choose an integer J≥1 and J layer values Λ⊂F_b so that no three distinct elements of Λ are an affine image under a map z↦u+v z, v≠0, of three distinct elements of {c_0,c_1,c_2,c_3}. This is always possible for fixed J and sufficiently large b by elementary finite greedy: when adding a new value exclude already used values and, for every two previous distinct values and ordered triple of distinct c's, exclude the unique possible third value determined by the affine map sending the first two c's to those two values. This is a bounded finite number depending only on J; if a newly completed forbidden triple existed one could order its previous two first and new value third. For J=1 use any layer.

Physical coordinate centers are all tuples in the union of layers

    x_0+x_1+x_2+x_3=0,
    c_0 x_0+c_1 x_1+c_2 x_2+c_3 x_3 ∈ Λ,

with all extra address factors fixed. Each single specified layer has b² elements and its projection onto any two of the four code coordinates is bijective: solve the remaining two linear equations, determinant the difference of their distinct c-coefficients. Each layer is distance≥3; their union distance≥2 (one-coordinate difference cannot preserve the first equation). Total capacity J b². In each specified x_0-address the union contains exactly Jb centers. Choose M active coordinate centers from this union, spreading their counts over the b possible x_0 values so each has at most ceil(M/b) active centers; such a distribution exists whenever M≤J b². All chosen center tuples are distinct actual pure radial marks.

Each center has S=sum(all a_i−1) actual Hamming-distance-one tangent arm labels. No terminal vertex is itself another active center. An arm varying a code coordinate outside F_b, or an extra address factor away from its fixed value, is private to that owner: any center differing from that terminal in one actual coordinate must restore this coordinate, and if the code-coordinate case, the first sum determines the unique restoration. For a terminal all code coordinates in F_b with all extras fixed, let t=sum_i x_i≠0 (the changed field value differs from center value). Candidate neighboring center in direction i uniquely restores x_i↦x_i−t and has second sum ℓ_i=∑c_jx_j−c_i t. These four distinct values are an affine image of the c_i; at most two belong to Λ by its choice. Thus each physical terminal belongs to one or at most two selected owners. In particular, for a shared terminal its incident arm directions are distinct.

There are at most R=12(J−1) shared arm labels at each owner. Indeed at a center of layer ℓ, an arm in a code coordinate i shifted by t≠0 can have another owner in direction j≠i only if the layer ℓ+(c_i−c_j)t lies in Λ\{ℓ}. Each choice of j and of that other layer gives one t, at most 3(J−1) per i, total R. All extra-factor arms private. This bound holds after selecting any subset of centers.

A terminal represents one physical vertex, with weight 1 or 2 equal to its number of actual owner labels. A channel assignment must give this vertex a single channel, and each owner S distinct channels. We will arrange balanced weighted loads among q channels, and also bound per-address number of terminals of any channel.

## 2. Exact balanced channel assignment despite shared vertices

Fix q≥S, p=N−q, M≤p,q. For the local column or row capacities at width 1≤D≤S, take M=floor(qD/S) or M=ceil(qD/S), respectively, and μ=MS/q. Then |μ−D|<1 unless equal. A smaller column active count can be obtained after proving its full floor capacity by removing active designations at the same p radial tuple. We treat two cases.

### 2a. Low-count case via a single distance-three layer

If q or D lies below the thresholds in the next case and M≤b², choose centers in only one distance-three layer, still spread evenly over x_0 (each there has b centers). No shared terminal vertices exist. The accepted equitable coloring method applies: make a bipartite multigraph owner↔actual address, one terminal edge, split address vertices into copies of incident degree≤q, proper q-edge-color using bipartite multigraph coloring. Swap colors along alternating paths to make color class sizes differ≤1 (sum squares decreases). Then every owner S distinct channels, balanced loads, and local multiplicity of a channel at most the number of address copies. No high-D assumptions needed.

### 2b. General sparse-shared case

Use the J-layer code above and R bound. Put E0=4R+4 (even integer). Assume

    q≥16(S+R+2),      D≥10(E0+2).                 (B)

Assign each shared physical terminal (weight2) first, greedily to a channel not already used by either owner, and with shared load≤E0 after assignment. At most 2R channels forbidden by owner conflicts. A channel without room for two more shared labels has current shared load≥E0−1, so at most MR/(E0−1)≤q R/(4R+3)<q/4 such channels. By (B) these two counts sum to <q. Thus all shared assignments fit. Let s_j denote shared load of channel j, 0≤s_j≤E0. Each owner forbids at most R channel colors for subsequent private arms, and no shared channel is repeated within an owner.

Now take the bipartite multigraph owner↔address of the private terminal vertices (one label each). Split each actual address into copies of degree ≤floor(q/4), and constrain each owner not to use its forbidden shared colors. A greedy proper edge coloring with q colors exists: for an uncolored private edge, used colors at its owner/address-copy endpoints plus forbidden owner colors total ≤S−1+floor(q/4)−1+R<q by (B). Denote private color counts c_j, total label loads L_j=s_j+c_j. We will exactly balance these loads while retaining properness and owner restrictions.

**Approximate balancing.** If largest L_A and smallest L_B differ by >E0, the two private color classes A,B form a union of alternating paths/cycles. Number of A-excess paths minus number of B-excess paths is c_A−c_B=L_A−L_B−s_A+s_B>s_B because s_A≤E0. Swapping along an A-excess path transfers one private arm from A to B and preserves proper coloring (edges inside alternating components). It may be forbidden only at a path endpoint which is an owner forbidding B; internal owners already had both colors, so are allowed both, and address-copy endpoints have no restriction. The number of such owners is exactly s_B (one shared label per owner channel), and different paths have distinct endpoints. Thus at most s_B A-excess paths are blocked. Some permitted path swap exists. Since L_A−L_B≥2, sum_j L_j² decreases. Repeat until max/min total load gap≤E0. This does not change shared assignments.

**Exact final balancing.** On this new balanced-to-E0 tuple, |μ−D|<1 or exact, so every L_j≥D−1−E0 and every private class c_j≥D−1−2E0≥(4/5)D from (B). These bounds remain true under any operation moving one load from a maximum color to a minimum color (the total gap cannot grow). If some max total L_A minus min total L_B≥2, take one private edge e of color A (exists by lower bound). There are at least

    q−(S+floor(q/4)+R+2) ≥ 11q/16

candidate colors C≠A,B such that C is unused at both endpoints of e and not forbidden at its owner; this follows from the private endpoint degrees and (B). Collect all private edges of these candidate colors. Their number is ≥(11q/16)(4D/5)=11qD/20.

We seek one such edge f eligible for recolor to B. Edges ineligible for that recolor have either an owner already incident to private B or forbidding B, or an address copy already incident to private B. There are c_B+s_B=L_B such owner vertices (disjoint due restrictions), and c_B≤L_B such address copies. Since B is a minimum load color, L_B≤μ≤D+1. Their incident private edges total at most

    (D+1)(S+floor(q/4)) ≤ 5q(D+1)/16 < 11qD/20,

using q≥16S and D≥2. Thus some candidate-colored private edge f of color C is eligible for B at both endpoints. Since C unused at both endpoints of e, f is disjoint from e as an edge of the bipartite graph. Recolor e from A to C and f from C to B. Both moves preserve properness and forbidden owner restrictions. The total channel load C unchanged, A decreases one, B increases one, so sum squares decreases. Iterate while gap≥2. At each step preceding bounds still valid. This finite process gives exact floor/ceiling balanced loads for all q colors, with every owner S distinct channels including shared assignments.

For every actual address, a fixed channel occurs among its private terminals at most its number of split address copies (properness); it occurs among shared physical terminals there at most E0, because its entire shared label load ≤E0. Thus per-address target multiplicity is bounded by this number of copies plus E0. All coloring steps are finite combinatorial proofs, not random or generic substitutions.

## 3. Exact source and target frequency bounds by actual geometry

Use T=sum(t_i−1) in the three tags. At any address the number of distinct physical local terminal sources is at most

    Pmax = M + ceil(M/b) T,

because if all extra address coordinates fixed, address arms along the distinguished x_0 can arrive from every center (≤M), and tag arms arise only from the at most ceil(M/b) chosen centers at this x_0. If precisely one extra address coordinate differs from its center value, only the corresponding extra-axis arms from the x_0 center address can arrive, at most ceil(M/b); if more differ none. Thus the same bound works. For M≥1, q≥S,T and M≤q, we have Pmax/q≤2+T/b.

For any given value v in any one tag coordinate and one local address, the number of physical terminal sources with that value in the indicated coordinate is at most

    Lsrc=J(2b+T).                                  (F)

Indeed tag arms changing that coordinate to v contribute ≤Jb centers at local x_0; other tag arms need their center to have that fixed tag value at this fixed x_0, at most J centers by the two-coordinate projection property, and each has ≤T such arms. Address-arm sources with given tag value come from at most Jb total centers with that coordinate fixed (each layer has b after fixing one coordinate). Any shared terminal is counted at most as many times as its owner labels in these upper bounds. Values outside the field cause fewer centers, not more. This proof incorporates every actual extra factor arm.

Let B0 be a bound on local multiplicity of any channel. In case 2a take B0=max(1,ceil(Pmax/q)); in case 2b take B0=E0+max(1,ceil(Pmax/floor(q/4))). These counts bound local multiplicity as proved. Pick K integer, 1≤K≤n0, with q≤K n0². In the common unreserved alphabet of each tag coordinate choose q distinct transport tags from K cyclic Latin layers exactly as in the previous routing theorem. Every coordinate line contains ≤K transport tags; at any fixed tag coordinate value, at most K n0 transport tags occur (each layer contributes at most n0 such triples). Thus number of local target endpoints with any fixed coordinate value is at most

    Ltar=B0 K n0.                                 (F')

This includes repeated same-channel targets.

## 4. Choosing local path directions and avoiding all physical original sources

For a physical terminal incident to some tag-arm owner choose one such varying tag coordinate i. Choose a different tag coordinate j not among ANY of the terminal's incident arm directions (always possible among three tags, since ≤2 owners and their directions distinct). Let l be the remaining tag axis. Source tag in these positions is (v,s_j,s_l), where s_j,s_l are field-reserved coordinates of the chosen center and v differs from its i-coordinate. If the terminal has no tag-arm owner, its tag triple is entirely reserved; choose fixed i=1,j=2,l=3 and write its coordinates (v,s_j,s_l). In either case j is not any owner tag-arm direction of this terminal.

With its assigned channel target (a,b',c) entirely unreserved, use the same path template as before, with free unreserved x,y:

    (v,s_j,s_l) → (v,x,s_l) → (v,x,y)
                 → (a,x,y) → (a,b',y) → (a,b',c).

Require x≠b', y≠c, skip redundant v=a step. Every edge changes just one actual tag coordinate and holds the address fixed. No temp can be any active center (all tag coordinates there reserved) or original address-arm source (all tag coords reserved). At first temp, if v unreserved, already two unreserved values so cannot be tag-arm source. If v reserved, first temp has only j unreserved; if it were a tag-arm source of a local center, that center could differ from it only in j (all centers reserved). Restoring original terminal's j-coordinate then shows original terminal either that center (impossible, distance≥2) or a j-arm of that center. This contradicts choice of j. Later temps have at least two unreserved coordinates, so cannot be original tag-arm sources (at most one varying coord outside reserved). Thus every candidate temp automatically avoids all physical original sources irrespective of other path choices.

For any given local coordinate line, at most 3J first temps will designate it. For tag-arm paths, its variable axis j is fixed, and there are at most two choices of chosen initial tag direction i≠j. For each i, the remaining tag coordinate l and fixed s_l along with the actual x_0 determine at most one center per layer by the two-coordinate projection property. The fixed v determines at most one arm of such center. Thus ≤2J possible tag-incidence sources. For address-arm paths with no tag incidence the orientation is fixed; the two fixed tag coordinates (v,s_l) determine at most one center per layer anywhere by the two-coordinate projection property, so ≤J. This proves ≤3J designated first incidences regardless of shared cells. Designated penultimate target-line count is ≤B0K as before, by ≤K target tags on a line and their local repetition bound.

## 5. High-throughput local congestion by coordinate planes

The previous router used a cap obtained from total number of local sources/paths, limiting Pmax=O(n0). Here Pmax may be O(n0²). The new cap uses the exact source and target coordinate frequencies in Section 3.

At one actual address, maintain for each tag axis and each allowed free coordinate value its number of prior uses as free x or y along already routed paths, with cap

    Fcap=1+ceil(100 Pmax/n0).

Each path uses at most one free value in a given axis (x and y in distinct positions). The number of saturated free values (count≥Fcap) in any axis is therefore ≤Pmax/Fcap≤n0/100; choose new free values only among unsaturated ones, preserving cap. Every temp coordinate in any given tag axis is either its path's initial source coordinate value, its final target coordinate value, or that path's free chosen x or y in the given axis. Each path contributes at most four temps. Consequently for any fixed axis and any fixed coordinate value, the number of all previously occupied temp vertices in that coordinate plane is at most

    W = 4(Lsrc + Ltar + Fcap).

This is a uniform bound for all planes, both reserved and unreserved values: sources and targets are fixed multisets satisfying (F),(F'), and all free choices obey cap. Define regular line cap

    Ccap = 5+ceil(100 W/n0).

As before, each first temp designates its fixed line (v,s_l), penultimate temp designates fixed target line (a,b'), all other line incidences are regular. Reject any newly used regular line with current count>Ccap−4; since at most four new temps, every regular count remains≤Ccap. All total prior temp occupancy on any coordinate line is then ≤Ccap+3J+B0K by Section 4.

Crucially, for a variable family of lines with one fixed coordinate value and another coordinate value ranging over its alphabet (the remaining coordinate free), these lines are pairwise disjoint and lie in the SAME actual coordinate plane. The sum of regular occupation counts over that family is at most W, since each prior temp in the plane lies on exactly one such line. Therefore at most W/(Ccap−4)≤n0/100 lines in ANY such variable family are saturated. This replaces the former global 12Pmax bound, and remains small even when Pmax=O(n0²). All variable families used in selecting x or y below have one other fixed coordinate value. No arbitrary independence of line occupancies is assumed.

Require literal physical room

    n0 ≥ 100(Ccap + 3J + B0K + K + 12).            (R'')

Choose x from its n0 allowed values: reject saturated free value, reject at most three saturated regular line families (v,x),(x,s_l),(a,x) using the plane bound (fixed v,s_l,a respectively), reject if first temp previously occupied on its fixed line (v,s_l) (≤Ccap+3J+B0K candidates), and reject x=b'. First temp is not Transport since s_l reserved. Total excluded <.04 n0+Ccap+3J+B0K+1≤.05 n0 by (R''). Thus choose x.

Choose y from its n0 allowed values: reject saturated free value, reject at most four saturated regular line families (v,y),(a,y),(x,y),(b',y) (fixed v,a,x,b'), reject if second, third or penultimate temp already occupied or in Transport (each lies on one fixed line (v,x),(a,x),(a,b') with ≤Ccap+3J+B0K prior temps and ≤K Transport tags), and reject y=c. Total excluded <.05 n0+3(Ccap+3J+B0K+K)+1≤.08 n0 by (R''). So choose y. All fixed regular lines were already checked at x; designated lines need not be checked for regular count. New free values preserve cap, all new regular incidences preserve cap, and designated counts are independently bounded as above. Temp vertices on same path distinct after skipping v=a (reserved s_l vs unreserved y, x≠b', y≠c); they also avoid every prior temp and any actual Transport tag. They avoid source vertices by Section 4. Final target can coincide only with another endpoint of same channel. Repeat at each address. These exact finite occupancy inequalities prove disjoint routing, no probabilistic assumption.

## 6. Actual graph quotient, local mixed rank, global width split

At each source we have a local path holding address fixed to its assigned true full-unreserved transport tag. For each channel, connect all its local endpoints to the same common address by moving address coordinates at that fixed channel transport tag. Transport for distinct channels uses distinct tags, local temps and original sources avoid Transport, and only same-channel local endpoints may meet. Thus different channels give disjoint connected actual Hamming vertex sets, including all their terminals, no centers. Unused channels retain common-address vertex.

Apply the earlier pure graph quotient proof exactly: outside vertices are actual pure coordinate radial marks, and tree edge differences of each connected set are actual pure nonzero products (differ in exactly one true factor coordinate). There are exactly p=N−q independent radial marks, including the actual M active coordinate centers, and each terminal maps to its channel basis vector. A physical shared vertex is one basis vector used by both of its legitimate owners, each owner uses S distinct channel vectors by Section 2. Thus actual generic full-spark last vectors z_j give per-channel rank min(D,L_j) with balanced label loads, sum min(qD,MS), and full mixed rank min(ND,pD+MS). There is no abstract change of tangent spaces or radial mark counting.

As in previous graph work, nonzero minors give a nonempty open on the genuine base pure tuple and last-vector parameters with specified active labels. Independently specializing to different local witnesses for different last-axis blocks is allowed because the resulting finite nonempty opens meet on the same irreducible physical product. At each ordinary true critical p with q≥S and q≤p, split arbitrary last d into widths S and at most one remainder D<S. Prove the above local floor and ceil capacities M=floor/ceil(qD/S)≤q. For smaller column allocations, remove active designations from a true full floor-capacity witness maintaining the same p radials. For row allocation use required ceilings then append surplus actual tangent owners. The global floor/ceil sums are exact since width S has integral capacity q. This proves both signed ordinary ranks, including every primitive remainder, once the literal gates apply.

## 7. Uniform theorem with at least FOUR scaled base factors, any last d

Fix any at least four comparable scaled base dimensions a_i=w_i n with fixed positive integral ratios; allow arbitrary finite additional fixed dimensions≥2. Choose one scaled factor as x_0 address and three scaled as tags; all other actual factors are extra address with fixed center coordinates, but all true tangent arms are included. Then S=Θ(n), N=Θ(n^ell), ell≥4 scaled factors. Let true last dimension d≥3 depend ARBITRARILY on n with d≤N−S (balanced with respect to this last dimension).

At either adjacent actual critical p, q=N−p≥S. If X=N/(S+d)≥3S/2, the earlier high-occupancy theorem applies uniformly for sufficiently large n and all d≥3, since G≥2N/[(S+1)(S+3)]≫S (ell≥4). In low case X<3S/2, q≤3S²/2+1=O(n²), p=N−q≫q. It suffices local graph capacities at every D≤S, M=floor/ceil(qD/S)≤q.

Choose b as largest power of 2 not exceeding half the smallest of the four chosen scaled dimensions. Then b=Θ(n), b≥4 eventually, field labels fit, n0=min_i(t_i−b)=Θ(n). Choose a single fixed J large enough that J b²≥q uniformly in the low case. This is possible because q=O(n²) and b=Θ(n). For all large n pick J layers avoiding triple affine patterns by Section 1, and choose centers evenly over their x_0-addresses. R=12(J−1), E0=4R+4 are constants.

If q<16(S+R+2) or D<10(E0+2), then M=O(S)=O(n), uniformly: M≤q in the first case, M≤qD/S+1 in the second. A single distance-three layer of b²≫M centers suffices, so use Section 2a proper equitable coloring, still spread evenly over x_0. Otherwise Section 2b exact shared coloring applies. In both cases Pmax=M+ceil(M/b)T=O(q) (q≥S), B0 bounded by a fixed constant since q≥S→∞ and address copies are bounded using Pmax/q≤2+T/b. This holds uniformly over all q,D in the low case. Choose fixed K with K n0²≥q for all sufficiently large n, K≤n0 eventually. Lsrc≤J(2b+T)=O(n), Ltar=B0 K n0=O(n), Fcap=1+ceil(100Pmax/n0)=O(n) as Pmax=O(n²), and W=O(n). Therefore Ccap=5+ceil(100W/n0) stays bounded by a fixed constant. Literal router room (R'') holds uniformly for sufficiently large n. Every pure rank gate and code capacity has thus been checked simultaneously for all actual q,D in this low case.

The local and global physical graph proof now gives each true critical rank for every d in the balanced range uniformly at large n, with no arithmetic residue or fixed aspect constraint on d. All smaller/larger secants then follow by subset/span extension. d=2 can be treated using the earlier accepted at-least-four-scaled-plus-fixed-axes theorem separately. This covers the expected balanced full format ranks in the stated range, not unbalanced formulas outside d≤N−S. It does not establish the analogous claim with only three scaled base axes or arbitrary fixed dimensions independently of growth; those remain separate.

All coefficient labels in the Hamming graph construction are actual complex coordinate pure tensors and actual pure differences. Finite fields used above index distinct coordinate tuples only; no modular matrix rank is asserted as complex rank without the exact physical proof.
