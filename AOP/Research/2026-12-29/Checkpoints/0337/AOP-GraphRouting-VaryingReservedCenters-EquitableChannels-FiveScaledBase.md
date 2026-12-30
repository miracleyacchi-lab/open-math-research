# Varying reserved centers and equitable channels: five scaled base axes

30 December 2026 JST. Exact further strengthening of AOP-GraphRouting-SharedTransport-DistanceTwo-ReplicatedCenters-SixScaledBase.md, for independent review. Same actual pure graph quotient, same true global width-S split, and same bounded-congestion local routing (with explicit small modifications below). Replaces constant replicated centers by a genuine distance-three code with varying tag triples, and replaces ordinary cyclic assignment by equitable bipartite edge coloring. This proves the arbitrary-last-dimension balanced theorem with at least FIVE comparable scaled base axes. No general assertion for fewer scaled axes.

## 1. Actual center code on two address axes and three tag axes

Let the base have tensor factor dimensions a_i≥2, total N and S=sum(a_i−1). Choose three actual factor axes as tags, of dimensions t_1,t_2,t_3, and two other distinct actual factor axes as designated address axes x,y. Any other base factors also belong to the address set; their center coordinates are fixed at one chosen coordinate value, though their actual tangent arms remain present. Choose a finite field F_b with b≥4 elements whose elements can be injected as coordinate labels in each designated address axis and each tag axis. Reserve these b labels in each tag axis, leaving at least n0 common unreserved values per tag axis, with n0≥1. Choose distinct c1,c2∈F_b\{0,1}, and a subset G of g distinct elements of F_b.

For every x,y∈F_b and s∈G define a physical coordinate center with address coordinates x,y and all other address coordinates fixed, and actual tag triple

    Z(x,y,s)=(s, s+x+y, s+c1 x+c2 y).

The field operations only choose coordinate labels; all actual radial tensors and graph relations remain over C. Any subset of these g b² coordinate centers may be used as M active owners. Their full base Hamming mutual distance is at least three:
* Same address, distinct s: all three tag coordinates differ.
* Addresses differ only in x or only in y: put δ the nonzero difference and c=c1 or c2. Tag differences are δ_s,δ_s+δ,δ_s+cδ, three distinct field values since c≠0,1. At most one is zero, so tag distance≥2, plus one address difference.
* Addresses differ in both x,y: if every tag coordinate equal then δ_s=0, δ_x+δ_y=0, c1δ_x+c2δ_y=0, which forces δ_x=δ_y=0 since c1≠c2. Thus at least one tag difference, plus two address differences.

Hence every Hamming-distance-one tangent terminal is an actual distinct vertex across all owners, no terminal is any active center, and all M S terminals are private. In particular no shared-cell consistency constraints occur. At a fixed address, any selected center tag triples are coordinatewise distinct across s (all three vary by δ_s).

Fix p=N−q with S≤q<N, M≤p and M≤g b². We will route the terminals into q channels, with true balanced loads and no owner duplicate, and with bounded local multiplicity allowing repeated targets.

## 2. Local source counts and forced-line bounds

At any given actual address, tag-arm sources are from at most g centers at that address, each T=sum_{i=1}^3(t_i−1) arms. Address-arm sources come from center addresses differing in exactly one coordinate. If all nondesignated address coordinates equal their fixed values, at most two families of center addresses contribute: one varying x while y fixed, one varying y while x fixed. Each has at most b addresses and g selected centers per address, so at most 2gb such physical sources. This includes destinations with a designated coordinate outside the field alphabet (then fewer families possible). If a nondesignated address coordinate differs from its fixed value, only one such coordinate can differ if any address-arm source exists, and the source center address is uniquely determined by restoring it (with both x,y in their field alphabets); at most g sources. If more nondesignated coordinates differ, no source exists. Thus a uniform bound on number of local terminal sources is

    Pmax=g(T+2b+1).

Tag-arm source at a center address is a triple obtained by changing one coordinate of its reserved center triple; at least two coordinates remain reserved. Address-arm source is an entirely reserved tag triple of its neighboring center. If a tag-arm source and address-arm source coexist at the same address, that address-arm triple has tag distance≥2 from every selected local center (full center distance≥3 and address difference exactly one). Thus no pair of its coordinates equals the corresponding pair of a local center tag triple.

We will route every local source to a full-unreserved transport tag. For tag arms take i the varying coordinate, j its cyclic successor, l third. For address arms take fixed i=1,j=2,l=3. In these positions write source as (v,s_j,s_l), where for tag arm s_j,s_l are the reserved coordinates of its center and v differs from that center's i-coordinate; for address arm all three coordinates are reserved. The first temp vertex will change j to an unreserved x, fixing the pair (v,s_l).

In any single coordinate line (two coordinates fixed) at one address, there are at most THREE sources designating that first line. For tag arms, its varying line axis j fixes i,l cyclically, and s_l identifies at most one local center (all selected center tags have distinct l-values at same address); fixed v identifies one varying value. So ≤1 tag-arm source. For address arms, j fixed as 2, and fixed pair of source tag coordinates 1 and 3 identifies s and s+c1 x+c2 y. In the family of centers varying x at fixed y this pair determines x uniquely since c1≠0; in the other varying y at fixed x likewise c2≠0. Thus ≤2 sources when the local address has all fixed nondesignated coordinates. If a nondesignated coordinate changes only one center address may contribute, and s fixes the source, so ≤1. Total ≤3 in all cases. This is the only change from the former forced-first-line bound 1.

## 3. Equitable bipartite edge coloring gives balanced channels and bounded local multiplicity

Make a finite bipartite multigraph with one part the M actual owners, other part all addresses of tangent terminals; each private physical terminal gives one edge between its owner and its own address. An owner has exactly S edges. At an address at most Pmax edges occur. Split each address vertex arbitrarily into copies with edge sets of size≤q. There are at most

    B=max(1,ceil(Pmax/q))

copies of any actual address. The resulting bipartite multigraph has maximum degree≤q because q≥S. It has a proper edge coloring with q colors: standard bipartite multigraph edge coloring (or augment sides with dummy vertices to equal size, add edges including parallel ones to make a q-regular bipartite multigraph, then Hall gives a perfect matching and recursively decompose into q matchings, restrict to original edges).

Improve this proper coloring to equalized color classes. If two colors have sizes differing by at least two, their union is a graph of maximum degree 2 with alternating colors, hence its components are alternating cycles or paths, or single edges. Cycles and even-length paths contribute equal counts, while an odd-length path contributes one excess of one color. Some path has one excess of the larger color. Swap its colors along the whole path; proper coloring persists, and the sum of squares of all color class sizes decreases by 2(diff−1)>0. Iterate to termination. Then all q class sizes differ by at most one, sum MS. Assign the q colors as quotient channels, giving each owner S distinct channels and balanced global loads. At any actual address a channel can appear at most B times, because each of its split copies has proper color incidence at most one. This works for every M,q without the earlier greedy capacity restrictions of shared address arms, since all physical terminals are distinct.

## 4. Exact local routing with reserved varying centers

Choose integer K with 1≤K≤n0 and q≤K n0²; select q distinct full-unreserved tags from the K cyclic Latin layers on three common unreserved alphabets of size n0, so every actual coordinate line contains at most K target tags. Assign one distinct transport tag to each channel, all over the base. At any address each such target occurs at most B times by Section 3. Define

    C=5+ceil(1200 Pmax/n0), 
    n0≥100(C+BK+K+12).                            (R')

This is the exact physical routing gate.

At one address take each terminal source (v,s_j,s_l) in the chosen coordinate order of Section 2, with target (a,b,c) entirely unreserved. Use the same path template as the earlier shared transport source:

    (v,s_j,s_l) → (v,x,s_l) → (v,x,y)
                 → (a,x,y) → (a,b,y) → (a,b,c),

where x,y chosen in common unreserved coordinate alphabets, x≠b, y≠c, skip redundant v=a step. Every step changes one actual factor coordinate. We specifically verify no temp can be any original terminal source or active center even though reserved center triples now vary. An original address-arm source is all reserved, while every temp has at least one unreserved coordinate x. A tag-arm source has at least two coordinates matching a local center's reserved values. At the first temp, if v is unreserved, both v,x unreserved, so impossible. If v reserved, the only candidate fixed pair matching center is (v,s_l) (x unreserved). For a tag arm itself, s_l determines its own group uniquely among the local centers because their l-coordinates are distinct; v differs from that same center's i-coordinate. For an address arm, no pair matches any local center as shown in Section 2. Thus first temp cannot be any tag-arm source. All later temps have at least two unreserved coordinates, also impossible. Active centers all-reserved cannot occur. This proof does not depend on equality of reserved center coordinates; it uses their actual distinct coordinate values.

Now reproduce the previous exact congestion argument with first-line designated count 3 instead of 1, and target multiplicity B instead of g. First temp's fixed line (v,s_l) is designated; penultimate temp's fixed target line (a,b) is designated. Every other incidence of any temp with a coordinate line is regular. For any line, total designated first occurrences ≤3 by Section 2; designated penultimate occurrences ≤BK because at most K targets on a line and each repeated at most B. If regular line count≤C, total prior temp vertices on any line ≤C+3+BK. Each path has≤4 temps, so the total regular incidences of previous paths is ≤12Pmax; at most n0/100 lines have regular count>C−4. Reject usage of any such line in a new regular incidence, preserving all regular counts≤C after insertion (adds ≤4 temps).

Choose x to avoid at most three saturated-line variable families (pairs (v,x),(x,s_l),(a,x)), to avoid prior temp on its fixed first line (≤C+3+BK), and x=b. First temp automatically avoids transport tags since s_l reserved. In each variable family, different candidate x values identify distinct coordinate lines. Thus <.03 n0+C+BK+4≤.04 n0 forbidden by (R'), leaving a valid x.

Choose y to avoid at most four saturated-line variable families (v,y),(a,y),(x,y),(b,y), all prior temps or Transport tags at second, third, penultimate vertices (each lies in one fixed line with ≤C+3+BK temps and ≤K targets), and y=c. Thus <.04 n0+3(C+3+BK+K)+1≤.07 n0 forbidden by (R'), leaving a valid y. Fixed first/penultimate lines are designated, other fixed regular lines were already checked at x. Internal path temps distinct after redundant step removal, and no collision with prior paths or any Transport except assigned final target. The source/center avoidance was established separately. The induction repeats at any address, all local temp paths disjoint; final targets may coincide only within one channel. There is no geometric rank substitution in this routing step.

## 5. Actual pure graph quotient and local/global rank

All local paths hold their address fixed. From each endpoint, transport to one common address along its unique channel tag; no local temp or source can be a Transport tag, different channel transports distinct and endpoints they encounter only own-channel. Merge at common address (no distinct-hub capacity). Thus q pairwise disjoint connected nonempty vertex sets contain every actual terminal in its assigned channel, omit all actual centers; if a channel unused retain its common-address vertex. Choose a spanning Hamming tree per set. The earlier exact graph proof gives p=N−q independent genuine pure radial marks consisting of omitted coordinate vertices and real pure edge differences, including all active centers. Quotient has exactly one physical basis coordinate per channel, every actual reduced tangent owner has S distinct basis coordinates. Full-spark true last vectors z_j in any dimension D give independent sets per channel up to D, balanced load sum min(qD,MS), hence local expected mixed rank min(ND,pD+MS).

As before this supplies nonempty rank opens for any selected active labels, on the actual pure base tuple and true last-vector parameter product. If q≤p and capacities hold for all M≤q, split the full last dimension d into width S blocks and at most one residual D<S. At each local rank choose capacity floor(qD/S) or ceil(qD/S), both≤q. The sum floors/ceilings equals the global floor/ceil because full-width blocks have integer capacity q. Common finite rank opens ensure all blocks succeed on a single actual p base tuple. For column independence allocate p labels below capacities, and for row full use the ceil capacities then append any remaining actual owner tangent columns. Thus both true signed ranks follow in all residue classes, including primitive perfect ones. This invokes only the previously proved full physical last-axis splitting argument.

## 6. Uniform arbitrary last dimension with FIVE scaled base factors

Fix at least five scaled base dimensions a_i=w_i n, fixed positive integral ratios; allow any finite other fixed factors≥2. Choose three scaled factors as tags and two scaled factors as designated x,y address; all other base factors belong to address with fixed center coordinate (but full actual tangents). Then S=Θ(n), N=Θ(n^ell), ell≥5. Let true last dimension d≥3 depend arbitrarily on n in the balanced range d≤N−S.

For either adjacent critical p and q=N−p, q≥S. If X=N/(S+d)≥3S/2, the already accepted high-occupancy gate applies uniformly for all sufficiently large n and all d≥3, since G≥2N/[(S+1)(S+3)]≫S. In low case X<3S/2, q≤3S²/2+1=O(n²), p=N−q≫q.

Choose b to be the largest power of 2 not exceeding half the smallest of the five chosen scaled dimensions. Then b≥4 eventually, b=Θ(n), finite fields F_b exist, designated address alphabets fit, and each tag axis has ≥half its dimension left unreserved. Set n0=min_i(t_i−b)=Θ(n). Choose fixed g large enough that g b²≥q uniformly in the low case, possible with fixed ratios and q=O(n²). Then g≤b for all large n and the center code supports all needed M≤q. Pmax=g(T+2b+1)=O(n), hence B=max(1,ceil(Pmax/q)) bounded by a fixed constant (q≥S=Θ(n)). Choose fixed K large enough that K n0²≥q for all large n, K≤n0 eventually. C=5+ceil(1200Pmax/n0) is bounded, so routing gate (R') holds uniformly for all sufficiently large n. All constants depend only on the specified scaled ratios and fixed additional dimensions, not on d,q,D or n.

Thus the exact local graph theorem and global split prove both critical ranks for every d in this balanced range and all sufficiently large n. Subset and span extension give all secant ranks. d=2 can be inherited from the earlier at-least-four-scaled plus arbitrary fixed axes theorem; the present proof only claims high-occupancy for d≥3. Unbalanced d>N−S remains known separate classification, not expected-dimension claim. Unlike the prior arbitrary-last family thresholds of nine or six scaled base factors, this argument needs precisely at least five. No claim yet in fewer scaled base axes.
