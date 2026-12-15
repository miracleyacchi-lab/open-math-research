# RECT-H3 G46 — unequal marker deficits, source-specific Hall, and arbitrary high-count full windows

2026-12-15 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Initial shared main ff09d2acf0636d35f8beee015b76d3481448deca, both common ledgers read. Parallel upper-screen-and-quadruple-adjacency results (upper d band a>=26 and E=2b-1 b>=2a) preserved. These are general sufficient theorems in their specified parameter ranges, not unrestricted H3.

## 0. Genuine rows and setup

Use the notation and actual full normalization of G39/G41C/G45C. A=2s>=6, B>=5, L=A+B-2<C<(A-1)(B-1), R=ceil(ABC/(L+C))=sm+q, 0<q<s, m>=B, K_h=2B-M_h>=2, D_h=M_h-B with M_h=m or m+1. Full sets F_h (no own group), costs f_h=sum_{g in F_h}(K_g-2)<=D_h. Each source assigns P_h<=D_h-f_h distinct marker labels to non-full distinct targets. For target g, after own/full incoming third span elimination, ell_g=C-M_g-sum_{h:g in F_h}M_h, N_g=R-M_g-sum_{h:g in F_h}M_h when ell_g>0. Every ordinary exterior label gives the pair P_{g,1}y_i tensor z_i, P_{g,2}y_i tensor z_i. These are actual projected tangent rows.

A marker label j with target g may now use EITHER of the two first directions e_1,e_2 in that plane. This changes no full-normalization or coordinate-projection condition of G41C, since those concern the larger full perturbations and the source extraction kernel. At an unmarked i, choose actual extraction w with w_j=1 and all other marker coordinates zero. The actual divided difference in G44 §0 or G41C is linear in the two components of the small marker perturbation; choosing e_b gives
    (t_j-t_i)^(-1) P_{g,b}(y_j) tensor z_i
at g, exactly zero at every other non-full recipient. Full components have been subtracted by the existing normalized elimination. Distinct markers at one evaluation label are independent kernel directions by their marker-coordinate projections. The nonzero scalar can be removed. This justifies using either endpoint of an ordinary pair as the marked direction; it does not assume arbitrary independent evaluation rows. Each marker has one destination and one direction in the common graph. All full extraction opens remain the unrestricted ones of G41C.

## 1. G46A — antipodal degree graphs: arbitrary unequal deficiencies, parity padding, either endpoint

Local target dimensions K<=B, d>=2. Choose p distinct marked coordinates, 1<=p<=K, deficiencies 1<=r_a<=d-1 for a=1,...,p, set r_a=0 on other coordinates. Desired ordinary degrees e_a=d-r_a (positive), total H=sum_a e_a=Kd-sum_{a<=p}r_a. Set n=ceil(H/2), epsilon=2n-H. For odd H either add a dummy degree-one coordinate (whose image is always zero), if B>=K+1, or add one ordinary degree at a real coordinate. For the latter option use the augmented degree e'_a and permit the extra ordinary row to be redundant. Denote augmented vertex count by k0=K or K+1, augmented degrees by e'_a, including any dummy. Assume max e'_a<=n and n>=d. All label slots below have two distinct endpoints in this augmented graph; a dummy endpoint means zero in the true K-dimensional space.

### 1.1. Sparse ordinary edge construction

Place successive blocks of e'_a integer positions of each coordinate along a circle of length 2n. Join position i to i+n for 0<=i<n, and orient from i to i+n. Since each block consists of consecutive positions and has length at most n, no position is joined to another of the same coordinate. The degree of vertex a is exactly e'_a. The ordered pair type changes only at an endpoint of a block, projected modulo n. There are at most k0 such breakpoints (including 0), hence at most k0 distinct oriented types. Realize each type on one distinct basis vector of the B-dimensional middle factor by prescribing the two pencil images as its endpoint coordinate covectors (zero at dummy). This gives all n true ordinary pairs from a single pencil, not an independent pair at each label. No equal-degree pairing or parity of d/r_a is required. When dummy padding is used k0<=B by assumption.

### 1.2. Distinct marker slots

If e'_a>=2 for every marked a, there is a matching assigning each marked coordinate a different incident edge occurrence. For a subset of t marked coordinates the summed incident degree is at least 2t; each edge occurrence is counted at most twice, hence the union of incident slots has size at least t. Hall proves the assertion. A marker can occupy an edge at the head or tail, by §0. No need for opposite orientations of the same edge or a distinct basis type per marker.

When some marked degree is 1, this same argument need not hold, but any actual Hall matching on the above graph is sufficient. Alternatively, when B>=2*k0-1 and n>=p, there is always a sparse graph with distinct outgoing marked slots, even for degree-one marked vertices. Choose integers o_a with 0<=o_a<=e'_a, o_a>=1 for marked a, sum o_a=n. Such a choice exists because the lower total p<=n<=sum e'_a=2n. Set incoming counts i_a=e'_a-o_a. Match outgoing tokens to incoming tokens of a DIFFERENT vertex. Hall: a subset of outgoing tokens on one vertex a has at most o_a<=n-i_a available neighbors (because e'_a<=n); any subset on two or more vertices has all n incoming tokens in the union. The integral count matrix obtained is supported off-diagonal. If its bipartite positive-support graph contains a cycle, subtract the minimum weight on alternating cycle edges from those edges and add it to the other alternating edges. Row/column sums are preserved, all weights remain nonnegative integers, and at least one positive edge is deleted without adding a new support edge (all cycle edges were positive). Repeat until a forest. Thus at most 2*k0-1 oriented types, all degrees and outgoing counts preserved. Each marked vertex chooses one outgoing slot, distinct from other marker slots. B>=2*k0-1 permits the same pencil realization. In the odd padded case one may instead pad a real coordinate to keep k0=K if feasible.

These are finite explicit graph constructions for arbitrary parameters, with no search bound. When all marked degrees>=2 and parity is even, B>=K suffices for their sparse edge realization (as in G45 but now arbitrary unequal r_a, p can reach K, d and r_a may be odd).

## 2. G46B — source-specific selected-label Hall criterion

Partition the p marked coordinates among the actual distinct tagged sources: source h owns nonempty disjoint subset S_h, union all marked coordinates. Write b_h=max_{a in S_h} r_a. Fix any graph and distinct marker assignment as in §1. There are T=n-p unmarked *local slots* left; these slots are distinct from the p designated markers. For source h, unmarked actual labels (excluding ALL P_h of its markers, including those to other targets) are available up to M_h-P_h. We use either of two modes:

(S) select b_h such actual labels, assign them to distinct local slots none of whose endpoints belong to S_h. Call that allowed slot set A_h.
(U) select c_h>=max_{a in S_h}(e'_a+r_a) actual unmarked labels, allowed any nonmarker local slot. This needs c_h<=M_h-P_h. For any tag a of h at most e'_a of these c_h slots are incident to a, so at least r_a are nonincident; choose r_a among them. Tags of the same source in this mode do not have to use the same subset.

Write c_h=b_h in mode S. For all sources require c_h<=M_h-P_h. The label assignment exists whenever

    sum_h c_h <= T,
    c_h <= |A_h| for every h,
    c_h+c_k <= |A_h union A_k| for distinct h,k.              (1)

In mode U put A_h equal to all T slots. This is the exact Hall criterion for matching these c_h slots with the stated allowed sets. Indeed a subset of the request copies has a neighbor union depending only on the set of distinct sources involved. Single and pair sets give the displayed conditions. If at least three distinct sources occur, a slot (with at most two endpoint coordinates) is forbidden to at most two of them, since S_h are disjoint; hence the union is all T slots. (For any collection with a mode-U source it is also all T.) The global inequality gives the rest of Hall. Necessity for the given graph and mode requests is immediate.

For mode-S sources put
    a_h = sum_{a in S_h}(e'_a-1).
Then |A_h|>=T-a_h, since the incident-slot union has size <=sum e'_a and at least |S_h| of its slots are already removed distinct marker slots. Similarly the complement of A_h union A_k in the T remaining slots is contained in the smaller of the two forbidden sets, so its size is <=min(a_h,a_k). Thus (1) follows from the purely arithmetic sufficient conditions

    sum_h c_h<=T,
    b_h<=T-a_h (all S sources),
    b_h+b_k<=T-min(a_h,a_k) (distinct S sources).           (2)

These use no graph-specific free-slot count. In particular there need not be *any* slot free of ALL marked coordinates, and the number of selected source labels is not required to be the same for different sources. For graph-specific improvement use exact (1). For all-marked cases one can often use U mode with no avoidance requirement. In G45 all selected slots had to avoid the union of marked coordinates; that stronger requirement can now be dropped.

Proof of full local rank: label the selected slots by their respective source labels according to Hall, label the marker slots by their prescribed marker labels, and fill remaining ordinary slots arbitrarily with distinct eligible labels. Every local third vector is on a moment curve with distinct parameters (any d distinct ones linearly independent). At marked coordinate a ordinary rows give e'_a distinct incident third vectors; the actual extracted marker row contributes r_a distinct nonincident third vectors, selected by S or U mode. Together they include at least d different third vectors. At every nonmarked real coordinate there are at least d ordinary third vectors. The coordinatewise span is the whole K by d space. Dummy endpoints supply zero and cost only the allowed single-row parity padding. The determinant is a polynomial nonzero at this free-pencil/middle/third-coordinate witness. By generic pencil realizability G38 its nonempty open intersects the true pencil locus, and on actual raw factors the independent full-pivot/coordinate-extraction opens of G41C intersect it. This is exactly the same open-intersection argument as G45B/C; the witness need not itself have generic middle ranks. No source requires all its third vectors to lie in the local block.

## 3. G46C — global gate with arbitrary full sets, unequal local tag degrees and complementary dedicated rank

Take the setup in §0. As in G45C one may also have dedicated donors, each with NO outgoing full edges/tags, contributing all its labels to a single other target. For g let Q_g be the total dedicated label count and G_g=sum_{h dedicated to g}M_h*min(D_h,K_g-2). They are exterior and distinct from the tagged sources. If ell_g<=0 target done. If there are no tags, demand K_g ell_g<=2N_g+G_g. Otherwise use §1–2 with K=K_g, p the number of tags to g, variable r_a,d and parity padding, n local ordinary slots; require

    d<=ell_g,  n<=N_g-Q_g,
    2*(N_g-n)+G_g >= K_g*(ell_g-d)                         (3)

and local Hall (1) or its sufficient arithmetic version (2), with source count bounds and legitimate edge types/marker matching. Equivalently in unpadded even case the last inequality is sum r_a>=K_g ell_g-2N_g-G_g; with parity padding it is sum r_a-epsilon>=that deficit. Thus no parity assumption on d, r_a or sum r_a is necessary when padding is feasible. No negative budget is silently discarded.

For each g project by its full/own incoming third space, split remaining dimension ell_g into V+W of dimensions d and ell_g-d. Put exactly the n labels of §2 witness in V, all other exterior labels in W. Since dedicated sources not tagged and n<=N_g-Q_g, choose filler labels outside all dedicated donors. All normalized selected tag rows on V are genuine; their exact rank K_g*d follows from §2. W rank follows from G43B's no-full dedicated pool and G41D full-count ordinary recovery (or just ordinary cyclic proof G38 if no dedicated sources). Equation (3) supplies W capacity. Both rank opens in this target-specific third splitting intersect: their relevant projected third spaces are independent, and other raw factors free. As in G45C, different g need not have same split; for each g we obtain a nonempty open in the SAME unrestricted raw factors with a fixed FULL/tag/dedicated graph. The per-marker axis choices used for g are fixed simultaneously for the graph because a marker has a unique target; the entire vector to any other partial target is exactly zero. Intersect all target opens with full normalization and extraction opens, then lift actual tangent span by G39/G41C and apply its bounded integer-grid interpolation.

This extends G45C, not the more general fractional main pool with arbitrary outgoing full edges. It does not prove existence of a suitable graph for every format. When some low source sends tags to several receivers, distinct receivers may choose different local selected-label subsets of the same source, with genuine distinct marker directions; the proof never counts a single row in two receivers.

## 4. G46D — remove the divisibility condition of G45D.2

Let K>=4,w>=K,2<=x<=w+1 arbitrary integers, s=w+x+1,A=2s,B=K+w(K-2),m=2B-K,R=sm+1,L=A+B-2. Set

    C=(w+1)m+ceil((2xm+1)/K).                                (4)

No congruence condition is imposed on K,w,x. Let C0=m L/K=(w+1)m+2xm/K. Put ell0=C-(w+1)m, N0=xm+1, delta=K ell0-2N0. Thus -1<=delta<=K-2, C-C0=(delta+2)/K in (0,1]. Since C0>L (m>K), and direct expansion gives
    (A-1)(B-1)-C0=2x(K-2)B/K-1>1,
C is strict. The ceiling is exact:
    R*(L+C)-ABC=L+C-s*(delta+2).
It is <L+C and positive since delta+2<=K while C>=(w+1)m>=w(w+1)K>sK for w>=K>=4 and s<=2w+2. Hence R is the critical rank, q=1.

Use the same full cyclic next-w window as G45D.2, high at s-1. A low target without incoming high has ordinary deficit delta. A low target with incoming high has deficit delta-(K-2)<=0. High itself has the latter deficit less ell0-1, hence ordinary. If delta<=0 all targets already cleared by ordinary rows. Otherwise assign single marker h=g+1 to each g=w,...,s-2; as x<=w+1, these senders have a spare slot, and no self/full edge. Choose r as least positive even >=delta, d=r+2. Then r<=K-1, d<=K+1, ell0>=2xm/K>=4w>=K+1, n=(Kd-r)/2<=K(K+1)/2<=N0, M_h-1>=r. By G45C with p=1 (or §3) every positive target cleared. All parameters of (4) are covered, even when the old requirement K|4-8wx fails. Rectangular formats are those with A!=B; unbounded such families are immediate, e.g. odd K and even w ensure B odd, A even. For K=4, x>=3 yields the previous unbounded negative t=1 range with additional rounding flexibility. No archive-wide nonoverlap claim.

## 5. G46E — arbitrary number of high groups, full edges and negative layers

### 5.1. General exact arithmetic gate and graph

Let q>=2,K>=4,w>=2 be integers. Set
    s=q(w+1), x=s-w-1=(q-1)(w+1),
    A=2s, B=K+w(K-2), m=2B-K, R=sm+q,
    L=A+B-2, E=AB-R=sK-q,
    C=floor((R-1)L/(E+1))+1.                               (5)
Assume the critical range and ceiling checked by the exact inequalities L<C<(A-1)(B-1), (R-1)(L+C)<ABC<=R(L+C). Put
    ell=C-(w+1)m-1, N=xm+q-1, Delta=K ell-2N.
If an even r>=2 exists with
    Delta<=r<=m-1, r+2<=ell, (K(r+2)-r)/2<=N,              (6)
then H3 holds. These are simple sufficient arithmetic conditions, not a test requiring huge tangent matrices.

Arrange q high groups equally spaced, e.g. at indices h congruent w modulo w+1. Every cyclic window of w+1 groups contains exactly one high. From each h put full edges to next w groups. Its remaining kernel budget is EXACTLY one: D_h=w(K-2)+z_h where z_h is its high flag, and full cost w(K-2) minus the number of high groups in its outgoing window; z_h plus that count equals 1. Send its single remaining tag to h-1 modulo s. The destination is neither self nor full. Every target receives one tag. The own+incoming full labels form a w+1 consecutive window, hence their count is (w+1)m+1; ell,N as above, same for every g. Low ordinary deficit Delta, high Delta-ell<=Delta. In every g choose p=1,d=r+2, local n=(K_g d-r)/2 (<=N), and r actual unmarked evaluation labels (M_h-1>=r). G45B/C (or §3) clears V; all W ordinary capacity holds by (6). No high-ordinary requirement, no full partial-donor fractional pooling, one marker per source. This proves the exact relaxed gate. The next subsection proves it in an explicit unbounded region with NO divisibility or numerical-check condition other than simple lower bounds.

### 5.2. Unconditional family q>=2, K>=16 q^2, w>=K

For arbitrary such integers (5) satisfies the assumptions and (6). Here is the full inequality proof.

Let C0=m L/K=(w+1)m+2xm/K. Also L=(w+1)(K+2q-2), B>=wK/2, m>=wK, and L<=m since
    m-L=w(K-2q-2)-2q+2>=0.
C0>L. The real R and R-1 threshold difference
    R L/E - (R-1)L/(E+1) = AB L/[E(E+1)]
is >=2B^2/[K(sK+1)]>=w^2/[2(s+1)]>1, since s=q(w+1), w>=16q^2. Therefore C as in (5) is strictly above R-1 threshold and at most R threshold. It exceeds C0 because R-1>sm (q>=2 implies R-1>=sm+1). Thus R is the exact critical ceiling.

Bound the signed quantity delta=K(C-C0)-2q. Since
    (R-1)L/(E+1)-C0 = (q-1)*(L+C0)/(sK-q+1),
and C <= (R-1)L/(E+1)+1, and
    (L+C0)/m <= w+2+2x/K,
we obtain
    delta <= m*(q-1)*(w+2+2x/K)/(s-(q-1)/K)+K-2q.

The difference between the denominator and the numerator of that fraction is
    w+2-q-(q-1)*(1+2(q-1)(w+1))/K
    >= w+2-q-1/(16q)-(w+1)/8
    >= w/2,
using K>=16q^2, w>=K. The denominator is at most s=q(w+1), so the fraction is <=1-1/(4q). Hence
    delta <= (1-1/(4q))*m + K-2q <= m-2
because m>=wK and w>=16q^2. Also C-C0=(delta+2q)/K<=m/K+1. This proves strict upper critical bound, since
    (A-1)(B-1)-C0=2x(K-2)B/K-1>=B-1 > m/K+1.
The nonlargest axes are strictly distinct, since B-A=w(K-2-2q)+K-2q>0, and C>L. All hypotheses on parameters hold.

Each low target deficit Delta=delta-(K-2)<=m-2. Set r=2 floor((m-1)/2), d=r+2. Then r>=m-2>=Delta and r<=m-1. Since x>=K,
    ell>=2xm/K-1>=2m-1>=m+1>=d.
Also (Kd-r)/2<=K(m+1)/2<=xm<=N. Thus (6) holds analytically. H3 follows from the graph in §5.1.

Finally this family lies in the NEGATIVE layer t=q-1 with unbounded q, w and K. In the original E and f(t)=t(L-t+1) notation,
    E-(q-1)L=(w+1)[K-2(q-1)^2]-q>0,
    f(q)-E=q[(w+1)(2q-2)-q+2]>0.
Since f(q-1)<=(q-1)L, we have f(q-1)<E<f(q), E>(q-1)L. Thus every fixed t>=1 has an infinite family here, and t itself arbitrary. This is a different wide/full-window family from G45D.1 near C=L, with the number q of high groups unbounded (no q=1 restriction), full edge width w unbounded, and quotient dimension K unbounded. It is not a proof of every parameter in any entire negative layer, and we make no archive-wide priority/nonoverlap claim.

## 6. Scope and checks

All proofs are symbolic within explicit hypotheses. Finite checks (see REPLAY.md) include unequal/odd degrees, both marker endpoints, parity padding, degree-one transportation, actual normalized full/marker rows, exact relaxed many-q family arithmetic, and literal tangent rank. No claim that finite searches imply all parameters. Still open: construction/coverage of a graph for every format; general fractional main donor with full-receiver incidence; odd/odd; unrestricted Gale and H3; independent audit and Lean/official acceptance. The result uses fixed G38/G39/G41/G43/G45 lemmas, not an independent reconstruction of their proofs.
