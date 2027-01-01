# Common actual double-private-pole transfer without bulk/tail split

2027-01-01 JST. New finite physical floor gate, arbitrary n>=3 and A=a-n>=2. No fixed-width assumption, no tangent scan and no Lean certification. It replaces the separation of bulk vs tail donors in CP0478 by one common dense reserve allocation; the actual scalar/quotient source and root cancellation remain exactly the same. The former CP0478, CP0787 and pooled-tail estimates remain immutable. This note is separate from those estimates and can be applied INSIDE their finite near-balanced residual envelopes.

## 1. Exact statement (oriented b,c, not necessarily sorted)

Take a=n+A>=7, n>=3, A>=2, integer b,c. Put P=a-2, d=A-2, L0=d+1, F=(n+1)P and r=floor(abc/(b+c+P)).
Require the literal signed chart values
    h=r-nb, 1<=h<b, z=b-h,
    K=A c-r>0, E=K-nP>0, w=c-K>0, c>=2K,
    r-w>=(2d+2)K.
For the exact physical low packets and literal roles write
    g=ceil(P/L0)=1+ceil((n-1)/L0),
    M=2g-1, Cap=(n-1)M, pcount=floor(z/g),
    Llast=P-(g-1)L0, 1<=Llast<=L0,
    Dlit=(n+1)*((g-1)*ceil(L0/E)+ceil(Llast/E)),
    Q=ceil((w+F)/E), e0=Q E-w-F.
Here Dlit counts clusters of h donors, NOT the number of low groups. Assume
    z>=g, Q-Dlit>=M, h Q<=z,
    pcount>=h Dlit+(h+E)(Cap+M),
    (n-1)z-Cap h Dlit>=w.
Then the actual characteristic-zero affine tangent sum at r marks is independent, dimension r(b+c+P). Every smaller mark count inherits independence by deletion. No assertion about strict V24 or square ceilings beyond their separately stated scopes. No boundedness assumption on h,E,K, no floor plateau approximation, no requirement that the format be near an integer-density limit. The same gate may be tested on either orientation. The exact auxiliary count e0 is in [0,E-1].

## 2. Inherited true physical coordinates

Use CP0478 actual mixed left chart, z low groups of n physical marks and h high groups H of n+1, original scalar nodes t_l. Its actual low coefficients are G_j in U=C^K. Literal divided columns
    E_l(G_j)(u)=sum_i X_li G_ji h_(i,t_l)(u),
    h_(i,s)(u)=[(u-lambda_i)^(d+1)-(s-lambda_i)^(d+1)]/(u-s).
ALL scalar X row parameters independently free in the actual paired-polynomial chart. The h_(i,s) for any L0 distinct lambda_i give a basis of Poly_d; the top k coefficients for k<=L0 distinct i have nonsingular triangular Vandermonde (coefficient at degree d-m has degree m in lambda_i with nonzero leading coefficient). The actual common lower-interpolation quotient Z0 has dimension w, genuinely generic conditional generic X,nodes from the paired-poly Grassmann lemma. This is NOT an assumption of independent raw pole matrices or arbitrary E_l entries.

Partition z low groups into pcount packets of sizes g,...,g plus possibly residual z mod g in last, so all sizes g..M. Genuine low->low ordered-pair routing internal to packets only. By exact audited GeneralLeftDensity §1 (apply independently inside each packet), each packet of m groups has full mnP low rows, with a local witness allowing ANY prescribed common coordinate E-plane R_packet as residual, i.e. direct R_packet^m. Its node denominators must be nonzero within packet and its generic nodes free as in that source. Final generic low kernels need not split by donor. All uses of direct R_packet^m below are only nonzero-minor witnesses in a packet-local rank-open argument.

For exactly w physical low reserve labels, at most n-1 per low group, choose Q_l=1 on these labels, 0 elsewhere, and actual N_Hj=a_Hj N_j where N_j is the product of the selected own-group reserve roots. Legal degree<=n-1. Own-root and high target Q N corrections vanish exactly. On the actual low+high literal-free tuple, aggregate repeated-node correction cancels as in CP0478 §2, leaving coordinate moment constraints on the SAME w reserve labels for EVERY high H:
    sum_j a_Hj w_l(G_j)/P_(j,unselected)(t_l).
Here w_l(G)=sum_i X_li G_i, own-group w_l(G_j)=0, so canceled own value is legitimate. The removed high factor P_H(t_l) is nonzero at finite generic nodes. High literal source contribution at s=t_l is the actual polynomial
    J_Hj,s(u) E_l(G_j)(u),
    J_Hj,s(u)=[N_Hj(s)P_j(u)/P_j(s)-N_Hj(u)]/(u-s),
where P_j is the original full n-root product. The scalar a_Hj is the SAME in both formulas, a free physical high->low parameter. These are precisely the CP0478 normalized high rows modulo the inherited actual cancellation; no replacement of the real map by independently chosen literal and moment matrices.

## 3. Cluster roles and physical donor placement

At EACH high target H, enumerate its n+1 actual high labels by p=0..n. Take the same L0 literal colors (distinct coordinate axes of U). For each p choose g polynomial families. The first g-1 families use all L0 colors; the last uses the first Llast colors only. Partition each family's color list into positive chunks of size l<=E. Thus each H uses Dlit literal donors, and sum of their assigned literal color counts is exactly (n+1)*[(g-1)L0+Llast]=F.

For every role (high relative label p, family f, chunk index) make one literal cluster of h low groups, one donor for each H. Thus Dlit literal clusters in total, h Dlit literal donors. Place all these donors in DISTINCT physical packets, one per packet, possible by pcount>=h Dlit. Their packets will supply NO reserve labels anywhere (so N_j=1 for every literal donor). Each literal cluster has E-l moment row demand, where l is its chunk's literal-color count, the same for all of its h donors.

Remaining Q-Dlit clusters are ordinary. Choose exactly h(Q-Dlit) distinct remaining low groups, possible by hQ<=z; groups not chosen will have all a_Hj=0. List the chosen ordinary donors packet by packet; assign cyclically to Q-Dlit cluster indices. This gives exactly h donors per cluster; within one packet its at most M selected donors go to distinct ordinary clusters by Q-Dlit>=M. Since literal and ordinary cluster identities disjoint and literal donors all in different packets, no cluster contains two donors in one packet. Assign every cluster's h donors bijectively to high H. Set a_Hj=1 for its assigned H and 0 otherwise; unused groups have all zero. A donor contributes to only one high target; it will simultaneously serve its own moment rows AND, when literal, its own high literal chunk.

Every ordinary cluster needs E moment labels, except one which needs E-e0 (positive). Such cluster exists by Q-Dlit>=M. Total demand over Q clusters is Q E-F-e0=w, EXACTLY the required shared reserve dimension. If a literal donor has l=E then its cluster needs zero moments; no artificial row required.

## 4. Joint actual physical reserve allocation (integral capacity Hall)

In each low group fix one private label position to leave unselected. A packet of m groups can supply up to m(n-1) actual other labels. Exclude EVERY packet containing a literal donor, total h Dlit packets, capacity loss at most Cap*h Dlit. All remaining packets have positive capacity in [g(n-1),Cap]. Cluster C is forbidden every packet containing any of its h donors. Allocate its m_C<=E labels to distinct allowed packets, allowing each packet up to its actual capacity. Use a bipartite graph with integral demands, capacities and one edge per admissible cluster/packet, capacity1.

For any S of cluster vertices, the available contribution of packet p is min(cap_p,number of allowed edges from S). Each packet is forbidden at most M cluster indices (each selected donor belongs exactly one). If |S|>=Cap+M, all available packets have at least Cap allowed cluster edges, so their full capacity is offered; total >=w by last gate in §1. If |S|<Cap+M, at least
    pcount-h Dlit-h|S| >= (h+E)(Cap+M)-h|S| >= E|S|
ordinary packets are outside all forbidden donor packets for S. Every such packet offers at least 1 for nonempty S (empty cut trivial), covering the subset's total demand <=E|S|. This verifies every integral Hall cut exactly. Hence flow exists. Choose in each packet distinct available nonprivate physical labels for its assigned cluster edges, at most n-1 per low group. A packet has at most one reserve label of any cluster, and no reserve label of a cluster whose donor occurs there. No reserved labels occur in literal packets. These are one common real roster of w labels, not per-high virtual copies.

## 5. Genuine moment normalization at cluster private poles

For each of Q clusters C choose distinct generic centers p_C, all away from ALL high nodes. Every donor j in C uses its fixed unselected private root near p_C:
    t_private(j)=p_C+epsilon alpha_j.
Every physical reserve label l allocated to C has t_l=p_C+epsilon beta_l, offsets mutually distinct (also distinct from alpha_j within that cluster). Ordinary other unselected roots are generic away from centers/high nodes; unused groups have no high activity. For a literal donor j assigned to (H,p) add a SECOND private root
    t_second(j)=s_(H,p)+eta kappa_j
with nonzero distinct kappa for the donors of that high node. These are actual n physical roots: n>=3, and its entire packet has no reserve labels, so no selected root conflict. Its remaining n-2 actual roots may be arbitrary generic. We need two genuinely independent root positions, not independent coefficients substituting for one position.

First take epsilon->0, at fixed eta nonzero. Scale each coordinate moment row (H,l) for cluster C by epsilon*(beta_l-alpha_(the unique donor of H in C)); its a array is 1 at this donor, 0 at other H, and other cluster poles stay away. The scaled row tends to a nonzero scalar times w_l(G_j) on exactly the donor of H in C. Its other unselected factors nonzero since its second private root (if any) is near a high node away from p_C. All competing donors outside C vanish in this scaled row. Exact normalized own-root cancellation already made all selected reserve roots removable; even if l belongs to another donor's group, no extra pole survives. At eta->0 (next) these nonzero row factors remain nonzero as long as generic centers avoid high nodes and other free unselected roots avoid them. Row scalars can be divided out.

Thus the normalized moment rows in every cluster are the SAME m_C actual scalar X label evaluations on each of its h assigned donors, not different arbitrary row vectors per owner. Inside any packet all scalar nodes remain mutually distinct in both normalized limits: at most one donor root or one reserve label per given cluster, never both; non-cluster generic roots avoid every center; at most one literal donor per packet, its second root converges to an actual high label outside ALL low packets. In particular local low-rank source denominators stay nonzero. For generic p_C and choices of free roots, within a packet distinct cluster centers are independent variables and all other roots independent, including the at most one literal second-root high node, so the inherited packet rank-open witness remains valid on this parameter chart.

## 6. Common X and low+moment rank; genuine surviving literal directions

For each literal cluster role, fix a coordinate E-plane R_role containing its l designated literal colors, complete with E-l distinct other coordinate directions (any E<=K). EVERY literal donor's packet for this role uses the common R_role low packet-local witness from §2; it contains exactly one literal donor. Its m_C=E-l scalar evaluations on the shared external moment labels are the coordinate dual basis of the other E-l directions of R_role, zero on its l designated literal directions. These reserve labels are all outside all literal packets by §4. They are therefore independent free scalar X rows, not separately prescribed internal low rows. They annihilate exactly the l residual coordinate directions in every literal donor of that role.

Some ordinary donors may be in literal packets. For their clusters choose the shared ordinary m_C<=E external evaluations to be full row rank on EVERY R_role of a literal packet containing one of these donors. Existence: for each individual E-plane the unconstrained m_C scalar rows have a nonempty full-row-rank open, and intersect finitely many such opens in the same actual external scalar row array, not different arrays per donor. Ordinary cluster label sets are disjoint from the literal-cluster label sets, so these arbitrary choices are compatible with the just prescribed literal evaluations. All low packet X rows within literal packets independently support their local R_role witness, because no reserve label in any literal packet. Once normalized, these choices guarantee low+moment row rank on all literal packets and leave the l designated coordinate vectors for each literal donor in the exact kernel. Ordinary donor kernel variables in these packets (one truncated cluster allowed) can be set to zero for the upcoming literal rank witness. Unused donors have no high activity.

For an ordinary packet (no literal donor), separately choose generic local low packet witness with any common coordinate E-plane and all assigned moment rows full row rank on that plane for its donors. Their moment labels lie outside the packet and are distinct between clusters inside it. Hence simultaneous rank witness for all its assigned donor moments and all its low rows is a nonempty open on the SAME unrestricted scalar X, roots, and physical low->low perturbation arrays (normalization limit chart). One such rank open per ordinary packet. We do not need those separate witnesses to agree with the literal packet specialization; after even the full literal-packet joint low/moment/literal rank witness of §7, intersect its nonempty rank-open with ALL ordinary packet opens. Because normalized low and coordinate moment rows are block diagonal across packets, the ordinary groups can be set to zero in the literal witness. The actual final generic kernel is not assumed to have the special coordinate splitting.

## 7. Literal rank on the moment kernel, with jointly realizable two poles

For a literal donor j, N_j=1. Let s be its assigned actual high label in H. As epsilon->0 then eta->0, its actual P_j first private root becomes p_C, second tends to s, remaining roots free; set C_j(u) equal to the monic product of n-1 roots other than the second, so C_j contains p_C and n-2 further roots. Multiply all high literal rows by eta. At the assigned label j has actual leading polynomial, from the formula in §2,
    lim eta J_Hj,s(u) = nonzero constant * C_j(u)
because P_j(s)=(-eta kappa_j) C_j(s) with C_j(s) nonzero. At every other high label its scaled contribution vanishes (all high nodes distinct and other roots away). Ordinary donors and unused donors likewise vanish: their own selected roots factor as N_j and cancel in the ratio, while their unselected roots stay away high. This uses exactly the SAME a_Hj support as for moment, not a second independently chosen owner matrix. The l surviving moment-kernel coordinates of j contribute the l columns C_j(u) h_(i,s)(u) times nonzero row/column scalars X_si and private factors. All relevant high X scalar coordinates can be nonzero, independently of the reserve/low X rows.

It remains to prove the combined P literal columns at each high node independent, despite the required cluster center factor in C_j. We exhibit a polynomial rank witness on the genuine center and remaining-root variables. Index families f=0,...,g-1. For the first g-1 set limiting shifts e_f=f L0; final shift e_(g-1)=n-1. Because g=ceil(P/L0)=1+ceil((n-1)/L0), we have 0<=e_f<=n-1 and first intervals [e_f,e_f+d] pairwise disjoint, spanning all degrees 0,...,(g-1)L0-1. The last family has exactly Llast=P-(g-1)L0 colors. At the normalized polynomial specialization C_j(u)=u^e_f in each family (column rescaling permitted in this determinant rank witness), all first g-1 families' full L0-color blocks give those disjoint monomial spaces. Modulo their direct sum, the final family u^(n-1) h_(i,s) for its first Llast colors gives the top Llast coefficients of h_(i,s), which are a nonsingular triangular Vandermonde in distinct lambda_i. Thus these exactly P columns are a basis of Poly_(P-1), for EVERY high label, on the same lambda_i and literal-color choice.

To realize this determinant witness in the actual allowed C_j parameter space, for every family use the monic degree n-1 polynomial
    u^e_f (u-T)^(n-1-e_f)
for large T, and divide its columns by (-T)^(n-1-e_f) when comparing to u^e_f. Choose each role-cluster center p_C to be ONE root of this polynomial (0 if e_f>0, T otherwise). For all its h donors choose remaining n-2 roots from the other factors, independently indexed. This satisfies the exact required p_C factor for every donor. The construction may make several role centers coincide and several roots repeat; this is ONLY a witness for the *polynomial literal determinant*, not a claimed physical tangent rank at that singular specialization. Choose high nodes distinct and away from 0,T, so C_j(s) nonzero. For sufficiently large finite T all the literal determinants are nonzero (scale by the displayed nonzero factors). Consequently the polynomial determinants on the actual p_C/free-root parameter space are not identically zero. Perturb all role centers to distinct generic values and all remaining roots generic, avoiding every high label; all determinants stay nonzero. Thus this literal witness meets the generic within-packet node conditions required by §5. The possible moment normalization factors on these literal donors were divided out, and the exact localized kernel on the chosen R_role coordinate variables of §6 does not depend on the center values. We therefore never evaluate any low packet denominator at the singular polynomial witness. We use the literal nonzero polynomial open first, within the generic center chart where local low and moment ranks are realizable.

For all high labels the assigned donors and literal coordinates disjoint, scaled literal map supported on their own high label/H; exact joint rank hF on the actual surviving moment-kernel vectors at the literal packet specialization. It follows that the full literal-packet low+moment+literal rank block has a nonempty rank-open on the genuine common actual parameters. Intersect with the separate ordinary packet opens of §6. At these parameters, ordinary packet kernel variables may be set to zero to preserve the literal witness. All low+moments full and literals full on their common kernel. Total rank z nP+h w+hF. This does not count unused donor variables as rank.

## 8. Actual finite rank and quotient

At actual finite generic distinct physical nodes take eta first sufficiently small nonzero, then epsilon sufficiently smaller nonzero; normalized determinant witnesses imply genuine coordinate moment + literal rank. The normalized low matrix here is precisely the original audited small perturbation low->low group map. After returning from the two root limits, use the inherited actual conormal perturbation and aggregate literal cancellation at that finite physical tuple (CP0478 §8). No unjustified exact rank at coincident roots. The same genuine finite N_Hj=a_Hj N_j satisfies all own-root cancellations.

Need common quotient Z0 on all w reserve coordinates invertible. This follows from the exact gate r-w>=(2d+2)K: generic physical scalar X rows on complementary r-w labels make L_X=span{D^q X_i: q=0,...,2d+1} full independent there, by disjoint coordinate support Vandermonde witness. Thus the physical reserve coordinate vectors independent modulo L_X. Actual paired-poly Grassmann dominance conditional generic X,nodes chooses true quotient w-plane with invertible restriction on those w coordinates. Generic Grassmann/quotient rank and all achieved actual coordinate-row rank opens intersect. No special physical X choices are frozen at the quotient step.

Therefore CP0478 actual conormal dimension at most
    zK-(z nP+h w+hF) = zE-h(w+F) = abc-r(b+c+P).
The opposite rank bound is parameter dimension. This proves the §1 finite true floor theorem, irrespective of whether h,E,K bounded or whether b lies on a specific arithmetic plateau. In the strict sorted wedge a<=b<c<2b, prior V24 strict PAPER ceiling at bc1d81d8fc7d682cf829aa767a37f898dbeffad2 is a separate dependency for all-rank conclusion; not used in this lower proof. In a square, the separate square upper remains mandatory.

## 9. One actual arithmetic/packet example, no sweep

(8,129,136), oriented n=A=4 and literal r=517, satisfies all gates. Exact h=1,z=128,K=27,E=3,w=109,F=30,g=2,M=3,Cap=9,pcount=64,Dlit=10,Q=47,e0=2. Check hQ=47<=128, pcount>=10+(1+3)(9+3)=58, total conservative physical capacity 3*128-9*10=294>=109, and r-w=408>=162. This lies below CP0787 and pooled even effective envelope boundaries; the direct finite gate applies with physical actual donor and reserve labels. This is an illustration, not a claim no earlier local source could also cover it.

verify_gate.mjs reads an arbitrary sorted/oriented input and evaluates §1 with BigInt. For the one example it also materializes the actual packet labels, donor cluster roster, and max-flow reserve allocation (exact all finite counts). The arithmetic replay is not a numerical tangent rank proof; rank follows from the mathematical argument above. No whole-format scan, no claimed completion percentage.

## Immutable source provenance

All paths relative to AOP/Research/2026-12-29 at immutable 4eea452d770d5cd52fc29847ee5d939fe6123307:
- AOP-2-BoundedIntegerApproach-InternalReserveBulkClusters-And-ColoredTail-ActualFloor.md blob 7318b82cb5b7da7d8443530bd1431e0129517362, CP0478 prior actual floor (root PASS in CP0586 synthesis). Preserve its actual normalized formulas and quotient lifting.
- AOP-2-PairedPolynomial-GlobalScalarERows-ActualQuotientGrassmannDominance-And-ManyPoles.md blob e49dc80c7d65511663fb9553abfc3a53843b5437, actual scalar/quotient chart §§1-2.
- AOP-2-GeneralLeftDensity-LowChunks-TypedAndRadoMultibase-NoHalfAxisGate.md blob 049fdaeb7b146cb09185d3b898255fe3dc2640b8, exact n>=3 low packet §1 and polynomial family shift §2; the new double-root and last partial Vandermonde specialization here verified separately.
- AOP-2-IntegerApproach-HOne-InternalReserveCancellation-PrivatePolePackets-ActualFloor.md blob 6bafbeb5a8bb8a2dc3519892837bdedc23532de4, internal reserve actual Q-root formula §2, low packet §3.
- AOP-2-ArbitraryFirstAxis-UnsplitRight-ActualSelectedPacketKernel-And-IndependentFullPoleMaps.md blob 4e156fff8026f975f0059f40bc6633f3bf60e6e7, inherited packet low routing. This note does not use arbitrary full-pole stack or independent unrelated E entries.
Independent audit requested. No H3 changes, no Lean claim, no official submission.
