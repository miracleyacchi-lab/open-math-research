# Regular-grid donor theorem: uniform actual rank reduction to within O(a) of rational-aspect critical ceiling

30 December 2026 JST. New stronger central aspect transfer, pending independent audit. It replaces conservative dropped-arm partner counts by ALL genuine local grid relations with exact difference leakage. Still conditional on one actual smaller receiver seed for a desired K; no claim entire AOP or even every aspect-ray critical count.

## 1. Exact regular grid base with simple occupied cells

Fix positive integers k≥l,u=k+l,U=l u,V=k u,n0=k l. Let a≥2 satisfy a l/u integral (hence a k/u integral) and a≤u². Put R=a k/u, C=a l/u: positive integers, R+C=a, R≤V,C≤U and U R=V C=a n0. There exists a SIMPLE bipartite occupied grid on U B-row coordinates and V C-column coordinates with row degree R, column degree C. Explicitly row p=0,...,U−1 occupies columns (pR+j) mod V for j=0,...,R−1. Distinct within row since R≤V; overall integers 0,...,UR−1 give every column C times. At each occupied cell put exactly one actual mark x_i⊗e_p⊗e_q with freely general A vector x_i.

The diagonal true B/C arm span decomposes by grid cell. At empty (p,q), row p C-arm contributions of R marks and column q B-arm contributions of C marks involve DISJOINT A vectors, altogether a independent generic vectors. At occupied cell they include its owner twice, so exactly a−1 distinct A vectors (including its own radial x_i) span codimension one; its true A-arm sweeps full A and fills. Every needed subset rank is a nonempty generic open on actual x labels. Thus local r0=a n0 occupied marks full. Local B/C-arm rank N_local−r0, true relation count for the full donor tangents r0(a−2) as parameter surplus. In particular the ordered row-neighbor + col-neighbor relations below account exactly that count; we need only their true algebra, not abstract relation independence.

For cross between two grid donors B_R×C_D, receiver C arms contribute row-degree R A vectors in each receiver B coordinate p, and donor B arms contribute col-degree C A vectors in each donor C coordinate q. These are independent label sets from distinct blocks; generic union is an A basis of size a. Thus each cross cell full, all owner/cross opens coexist. With m such paired blocks the baseline generic span at r0 m is full on (a,Um,Vm). This improves base assumptions compared to prior rational ray (no a≥kl+1 required, but a≤u² here).

Exact expected correction: abc/(a+b+c−2)=r0 m−[a n0(a−2)m/((U+V)m+a−2)]. Its limiting subtractand is D∞=a(a−2)kl/u². Hence eventual actual dimensional ceiling r0 m−K∞ with integer K∞=ceil(D∞)−1. The baseline grid alone is NOT the critical ceiling unless K∞=0.

## 2. Uniform K reduction, receiver seed and cross geometry

Let K≥0 satisfy
    K≤C(R−1)  AND  K≤R(C−1).
Suppose for some L≥1 there is actual full tangent span for dims (a,L U,L V) at r_R=a n0 L−K. Use its r_R actual true marks as aggregate receiver. Add K FICTITIOUS filler marks x_ℓ,y_ℓ,z_ℓ only for cross-rank analysis. Receiver generic rank-full seed open, fictitious coordinates otherwise free. Every extra donor is the actual regular grid from §1.

The augmented receiver of r_R+K=a n0 L marks can be specialized into L grid paired blocks, so its cross with every donor is full by §1. This gives a nonempty open on actual unrestricted receiver+filler factors and donor A vectors. Intersect with generic receiver full-seed open (conditional on hypothesis) and all donor baseline rank opens. For each fixed donor C coordinate q, donor B arms contribute S_q⊗B_R where S_q=span of its C A vectors from grid marks at q, dim C. Augmented receiver C arms contribute the a n0 L independent radial A×B_R products times the donor C coordinate q. Their combined span exactly full A⊗B_R; dimension sum is C·L U + a n0 L = (C+R)L U=a L U, so intersection zero and those receiver radial products independent. Deleting the K fictitious labels therefore leaves cross quotient of dimension K at EACH q, with basis the projected x_ℓ⊗y_ℓ. This projection depends on donor x at q, actual receiver and filler factors, but NOT donor x at any other C coordinate. Analogously at each donor B coordinate p the B_D×C_R cross quotient has dimension K with basis projected x_ℓ⊗z_ℓ; depends only donor x at p and receiver/fillers. The receiver need not itself remain grid once full seed generic open intersected; donor grid gives these literal coordinate decompositions. Filler factors may be arbitrary, no concentration or independent row choices assumed.

When m=L the receiver already full by hypothesis. For m>L simultaneously restore both cross deficiencies for each donor.

## 3. Genuine simultaneous B/C tilts and normalized ordered relations

On each donor grid mark i at occupied cell (p_i,q_i), retain its first factor x_i, and perturb its B,C vectors into aggregate receiver by
    y_i'=e_{p_i}+η w_i^B, z_i'=e_{q_i}+η w_i^C,
where w_i^B∈B_R,w_i^C∈C_R independently arbitrary. (All donors may tilt simultaneously toward the same receiver.) Old matrix-cell relations give exact actual tangent vector differences:

For ordered distinct u,v sharing the SAME B row p, choose A-arm at u in direction x_v and C-arm at v in direction z_u'. Their difference is
    x_v⊗(y_u'−y_v')⊗z_u'
      =η x_v⊗(w_u^B−w_v^B)⊗(e_{q_u}+η w_u^C).
Divide by η; genuine limit is
    x_v⊗(w_u^B−w_v^B)⊗e_{q_u},
in cross B_R×C_D. Pure C-side term absent at leading; higher receiver-receiver contribution O(η) harmless (receiver true core full).

For ordered distinct u,v sharing SAME C column q, choose A-arm at u in direction x_v and B-arm at v in direction y_u'. Divide their exact difference by η; limit
    x_v⊗e_{p_u}⊗(w_u^C−w_v^C),
in cross B_D×C_R. These are genuine simultaneous tilts of actual factors, valid for all η≠0 before taking limits, no reduced donor arm deletion or unknown diagonal subtraction. The leading row-overlap channels use only B tilts, column-overlap only C tilts; choose their parameters independently and require both sets of rank opens. At η=0 all original actual tangent columns persist by continuity, with their baseline span.

## 4. Exact cross-quotient rank using only the genuine shared difference variables

Fix donor C coordinate q. Exactly C donor vertices u at that q occupy DISTINCT B rows (simple grid). For each u its R−1 row-neighbors v are at other C coordinates. Across all those u, the row-neighbor labels v are distinct, because their B-row sets disjoint. Therefore there are C(R−1) genuine ordered relations at q with a different neighbor v for each. Their limit projection to the K-dimensional cross quotient of §2 is
    [x_v⊗(w_u^B−w_v^B)].
For this individual q, these span the quotient on a nonempty rank-open: fix a receiver+filler and donor A vectors AT q witness where augmented cross full. Choose any K of the distinct neighboring labels v and match them to the K fictitious filler directions. Set their A vectors x_v equal to corresponding x_ℓ, all w_u^B for u at q zero, and their individual w_v^B=−y_ℓ. Then the displayed quotient vectors are precisely its basis. Because these v are all outside q, this A specialization does not alter the chosen augmented cross rank at q. The shared difference weights are actual, not independent assignments per arbitrary pair; their independence here follows from distinct v and w_u set zero. This witness establishes a nonempty open on the FULL joint parameter space of actual receiver+filler factors, donor full grid x labels and shared w_B coordinates, even if the witness does not have every other donor/receiver property. All q rank opens therefore intersect generically, and can intersect the baseline receiver seed full and ALL augmented cross and donor diagonal/donor-donor cross rank opens. No need to set w_u=0 for every q simultaneously; the argument is nonempty opens on common parameters.

For fixed donor B coordinate p the identical reasoning interchanges B and C: its R marked u occupy distinct columns, hence R(C−1) distinct column-neighbor v outside p, independent w_C differences on this witness, and K missing filler x_ℓ⊗z_ℓ quotient directions spanned. Choose w_C independently from w_B, all p and q rank opens intersect. All donors use the same receiver/filler labels but independent donor x and tilt coordinates; each individual rank assertion nonempty on the common irreducible parameter space, finitely many intersection.

Thus at η→0 the original tangent span plus the normalized genuine relation vectors fills all donor-receiver cross blocks (K missing basis directions recovered at each coordinate), the receiver true own block, all donor diagonal blocks, and donor-donor crosses. A nonzero full ambient minor of these columns persists for actual sufficiently small nonzero η, where every vector is an ordinary tangent column or a true normalized difference in their span. Therefore
    generic rank at r0 m−K is FULL for EVERY m≥L
under the displayed K capacity and ONE receiver seed. This uniform repair does not require simultaneous diagonal corrections or assigning one tilted partner per missing receiver label.

## 5. Exact deficit comparison and genuine remaining obstruction

For k≥l, capacity min(C(R−1),R(C−1))=R(C−1)=a²kl/u²−ak/u. Limiting critical correction D∞=a(a−2)kl/u². Their difference is
    D∞−R(C−1)=a k(k−l)/u².
Thus capacity misses eventual critical overshoot by at most an order-a asymmetry term rather than order a². If k=l, capacities both equal D∞ (integers at even a); K∞=D∞−1 is within them. In that square-aspect case the actual critical ceiling PROPAGATES from any one valid receiver seed at desired K∞; this note does not supply that seed in every a and never infers whole theorem from capacity alone. More generally whenever K∞ meets capacity and a seed exists, exact critical ceiling follows for all larger scaling lengths.

When k>l, row-overlap B-side channel has surplus C(R−1)−K∞, column-overlap C-side channel has shortage K∞−R(C−1) potentially positive; total surplus across all coordinates is enough (a n0(a−2) relation count versus K∞(U+V), strict integer gap). But genuine row-overlap relations contribute ONLY B-side at this first-order pure grid tilt, and column-overlap ONLY C-side. Cannot simply redirect a count of surplus columns. Balancing requires actual additional internal donor deformation mixing these relations. This is the remaining mathematical step, not an independent-vector assumption. Preliminary candidate: perturb B coordinates of row-neighbor grid marks within donor, correct on an empty donor cell (whose B/C arms already full), generating second-order C-side leakage. Need a genuine joint rank proof including B-side elimination; not established here.

All ranks in the proved theorem use exact linear algebra and ordinary nonempty opens, no finite numerical assumption. This is a strict stronger uniform overshoot repair in the central rational-aspect setting, leaving an O(a) rather than O(a²) obstacle within grid-compatible parameters.
