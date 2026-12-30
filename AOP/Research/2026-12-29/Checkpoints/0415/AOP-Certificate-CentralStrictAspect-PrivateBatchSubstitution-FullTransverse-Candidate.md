# Candidate full transverse repair in a strict two-large-axis aspect regime (private batches, adaptive exact slots)

STATUS: this manuscript proposes a full true critical lower-rank proof under explicit strong graph and size gates. It assembles already accepted exact algebra and new multi-scale exceptional physical detector arguments. It is offered for independent mathematical audit; until that is complete, do NOT count it as a proved full AOP regime. It does not concern all integer aspects, all core sizes or the upper critical rank.

## 1. Exact counts and preliminary virtual rank

Use the actual shared nodal pure curve and all-mark ineffective factorization of the preceding sources. Let M=dim W, C=w−1, r a true LOWER critical rank (Δ=Mab−r(a+b+C)≥0). Let p,q,h,l,k,m as in the bounded-residual source, require p+q=M−1, p,q≥max(3,C+1). For this candidate keep strict virtual orientation h≤l,m≤k with the literal finite-forbidden projection gates below; in the intended sufficiently large fixed-core aspect regime m−h and l−h, and k−m, grow linearly. All actual degree/graph/capacity conditions below must hold. No claim every fixed aspect satisfies them.

Set d=pC, e=qC, E=r−lp−mq (HH owner incidence count in a no-LL graph). Require 0<E≤k. Choose a base low-row set U0 of e indices and base low-col set V0 of d indices. The BASE strip coordinate set is all low rows×V0 plus U0×(low cols outside V0), size

    D0=l d+(m−d)e=C(lp+mq)−ed.

The construction will actually repair all LH and HL directions by swapping strips in special private batches, consuming exactly ed additional substitute coordinates beyond this base set. At this point no graph is fixed; normalized product-Cauchy virtual matrix T0 depends ONLY on h,l,k,m, their vertex-product variables with total product equality, and effective motion variables, not on actual edge incidence. We choose virtual rank-open/coordinate measurements, then realize them by a connected graph with the required slots. This is legitimate by the shared nodal curve coefficient theorem and surjectivity of any connected graph product map; it would NOT be legitimate if virtual row/col labels themselves were independently prescribed. Final rank and physical detector opens will be imposed on the common actual graph parameter space.

## 2. Private-batch graph counts (actual graph constructed after slot selection)

Require enough vertices and ordinary owner incidences for the following exact construction. Constants d,e depend only on W.

Special low rows = all e rows U0. For each such row, choose p PRIVATE high cols, each with exactly one LH owner (that row) and q HH owners. Use all distinct private high cols, so count J_s=p e. Ordinary high cols (outside J_s) will have at most one HH owner, hence q or q+1 LH owners.

There will be exactly ed pairwise distinct special ALT low cols, selected in §4. For each alt low col, choose q PRIVATE high rows, each with that single HL owner and p HH owners. All private high rows distinct, count I_s=q ed. Ordinary low cols outside ALT have q HL owners in ordinary high rows only.

For high rows outside I_s, distribute their remaining ordinary HL total mq−I_s=q(m−ed) by divmod by p+1: n=floor((mq−I_s)/(p+1)), remainder s. If s>0, take n HL-only rows, one mixed row degree s HL and all others HH-only. If s=0, take n−1 HL-only and two mixed rows of HL degrees p and1, all others HH-only. Require n≥1, enough rows and at least one mixed HH owner. The mixed HH count E_mix satisfies 1≤E_mix≤p+1. The number of HH-only ordinary high rows is h−I_s−n−1.

Use q J_s distinct such HH-only rows and assign each ONE HH edge into a private high col, q rows per private high col. These special HH-only rows' remaining p HH owners all go to ordinary high cols. The private high rows' p HH owners ALL go to ordinary high cols, not private high cols. Also assign mixed rows' HH edges to ordinary high cols. All remaining HH-only high rows are ordinary HH-only repair rows. Their number

    h0 = h−I_s−n−1−q J_s ≥0.

Give every HH incidence outside private high cols its own distinct ordinary high col. This is feasible if the literal E−qJ_s lies in [0,k−J_s]. Thus ordinary high cols each have HH degree0 or1. The number of exceptional HH owners excluded from the first ordinary HH packing is exactly

    E_exc = p I_s + (p+1) q J_s + E_mix,
    E = (p+1)h0 + E_exc.

All constant exceptional counts are FIXED by the literal sizes and degrees before virtual slot selection. Every private high-col HH owner belongs to one distinct exceptional HH-only row; that row has only one private-col neighbor. Every private high-row HH owner has an ordinary high col unique to it. No HH edge joins two private vertices.

We will prescribe a bounded number of RESERVE low rows outside U0, all of whose LH marks must go into ordinary high cols WITHOUT HH. They include ordinary packing rows, substitute rows, selected special-col detector rows, and mixed ordinary-row detector rows. Their number is at most R+J_s+C q J_s+2 (overlaps allowed), all known bounds. There are k−E+(q−1)J_s ordinary no-HH high cols. Require enough to give each reserve low row p distinct private-to-reserves ordinary col neighbors; they need not be different across all possible choices, but for simplicity assign all distinct. After these fixed edges, remaining ordinary LH col degrees q or q+1 and remaining ordinary low rows p: use consecutive cyclic stubs, then two-switch connection among the nonreserve ordinary low rows as before. Sufficient literal condition, with N_res the actual reserve count (or its upper bound):

    k−E+(q−1)J_s ≥ p N_res,
    L_res=l−e−N_res ≥ q+1,
    p≤k−J_s,
    L_res p ≥ L_res+(k−J_s)−1.

Join reserve rows to that connected ordinary LH graph. U0 rows use their prescribed private high cols; those private high cols attach via their q HH rows, which also have p ordinary HH col neighbors. Thus all these vertices attach to main LH.

For ordinary HL low cols (outside ALT), construct graph with the positive ordinary HL row degrees specified above (n+1 rows), col degree q. Cyclic realization then same-sector two-switch connection if the literal p+1≤m−ed, q≤n+1, q(m−ed)≥m−ed+n gates hold. Mixed ordinary rows have HH edges to ordinary high cols, connecting main HL to main LH. Special alt low cols attach to their q private high rows, which each have p HH edges to ordinary high cols. Thus the entire actual mark graph is simple connected, has no LL owner, and meets all design incidences. This proves graph existence from these displayed arithmetic inequalities. No owner edge appears between a private high row and private high col.

## 3. Ordinary HH packing, virtual initial residual and finite-forbidden slots

Put m'=m−d>0, g_max=floor(m'/(C(p+1)))≥1, R=ceil(h0/g_max) (zero if h0=0). Require l−e≥R. Use R reserve low rows U_H outside U0. Pack the h0 ordinary HH-only high rows into groups of at most g_max, one assigned reserve low row per group. Each HH owner gets C distinct low-col slots out of the m' cols outside V0, disjoint within its assigned reserve row; every ordinary high col has one HH owner at most, so no sharing of its special HH support. Each of first R−1 reserve rows has unused hole count

    h_gap = m'−g_max C(p+1)<C(p+1).

Choose these unused cols as the SAME final bounded col set F_hole for all such rows. Last packing row uses some subset of the cols; if R=0 ignore all such rows.

The virtual remaining coordinate set S excludes base strips and all C(p+1)h0 ordinary HH packed slots. It consists of a full rectangle on L=l−e−R low rows and B=m' low cols, plus the last partially free packing row, plus at most R−1 hole rows whose allowed slots are all in F_hole. Its size is

    |S| = lm−D0−C(p+1)h0
         = hk + δ0,     δ0=C E_exc+ed+Δ.

Require (R−1)h_gap≤ed, so the full rectangle plus partial row (ignoring all holes) contains at least hk variables. The actual normalized product-Cauchy T0 has generic rank hk on that subset (all-rectangle and partial-row theorem), hence on S. Consequently ker(T0|S) has dimension δ0 exactly. Primary rank opens are chosen before constructing the graph, as explained.

Use the exact bounded-hole row/col projection capacities of AOP-Certificate-ProductCauchy-BoundedHoles-RowColumnProjection-ExactCapacity.md. We choose at most the fixed count

    N_need=ed+C E_exc

coordinate measurements adaptively from this actual virtual residual, killing one independent dimension per selection. Since Δ≥0, initial δ0≥N_need. Some groups require C fresh columns in one full row, avoiding previously chosen bounded col sets; some require C fresh full rows in one fixed col, avoiding bounded row sets. Require all literal source-block split gates of that projection lemma at these bounded set sizes (and L,B,available rows/cols large). A simple sufficient large-width margin is that B−h and L−h exceed the fixed overheads and N_need, with k−B large enough for all reserved high-col source groups, h≤L−1. Under fixed core and strict aspect away from endpoints, these margins grow linearly. We state these as required gates, not an automatic assertion. The projection capacity lower bounds allow selection even if Δ grows (not just δ0 bounded): after the previous fixed count D selections, the projected rank remains at least min(δ0,linear capacity)−D, enough for next group. In particular rows/cols forbidden only by finitely many prior selections can be avoided.

Thus choose a generic virtual T0 with all these finitely many needed rank opens and sequentially choose all slots of §§4,5 as independent coordinate evaluations on ker(T0|S). Equivalently their total combined rank with T0 is hk+N_need. The finite chosen slot sets become constants, for which the corresponding nonzero rank minors define open conditions on the virtual parameters. After the actual graph of §2 is constructed, pull those opens back through its vertex-product map and intersect all true detector/curve/denominator opens. This formalizes the graph-after-slot order and avoids any circular assumption on edge labels.

## 4. All LH/HL detector pivots by alternate strips

For each of the J_s private high cols (of a special low row u0∈U0), choose a fresh full low row u_j in the rectangle part of S, distinct from all prior such rows. Use projection (R) to select C independent coordinate evaluations in that row at low cols globally fresh (outside the bounded F_hole and all previously chosen alt cols). Call these C chosen cols V_j. Thus all V_j disjoint globally, and their total set ALT has ed distinct low cols exactly as needed for the graph. Each chosen c_(u_j,v), v∈V_j, is one of the ed SUBSTITUTE pivot coordinates. Add all u_j to the reserve set of §2. For a special low row u0, write V_(u0)=union of its p V_j, of size d.

Choose ineffective B strip motions:
- Every ordinary high col has only ordinary low-row LH owners, so Y_LH toward V0. For each ordinary low row the p actual LH detectors have square rank on its d coordinates in V0 via the preceding common rank-open argument.
- A private high col j has precisely one LH owner, in U0. Give its Y_LH support only V_j. The true C transverse detector of this owner has full rank on those C columns, via local ineffective surjectivity q≥C+1. Different private cols incident to u0 have disjoint V_j, so together full rank on V_(u0).

Choose ineffective A strip motions:
- Every ordinary high row has only HL owners in non-ALT cols, so X_HL support U0. For each low col outside ALT the q HL owners give full e detector rank in U0.
- Each private high row has its single HL owner in some v∈V_j (private j attached to u0). Define (U_v=(U0\{u0})∪{u_j}), size e. Give its X_HL support only U_v. All q private rows incident to that alt low col share U_v, belong distinct high rows and their local p≥C+1 detector maps give square full rank on U_v.

Every such detector choice is a nonempty rank-open; common edge labels and ineffective variables across owners are handled as before by finite open intersection (each individual row/col block's required variables freely assignable). Thus the union of LH and HL selector cells has EXACTLY no overlaps:
- For a row u0∈U0, LH uses its V_(u0), HL uses all other cols at u0, as the affected ALT cols remove u0 from their U_v. Therefore all U0 row coordinates consumed.
- For any row outside U0, LH uses V0; only substitute cells (u_j,v), v∈V_j lie there as HL selectors on ALT cols. No other HL selector outside U0 occurs.
Thus all C(lp+mq) transverse directions from LH/HL have accounted-for genuine independent strip/coordinate detectors, with selected cells union exactly base strips plus the ed chosen substitutes. No HL direction omitted.

For later HH exceptional repair choose one dominant col (v_j^*in V_j) per private J_s, and one dominant row (u_jin U_v) per alt low col v∈V_j (the substitute row itself). These are genuine velocity scale choices described in §6, not independent changes to the already fixed vertex products.

## 5. Exact remaining exceptional HH coordinate placement and rank opens

There are E_exc exceptional HH owners. Select exactly C independent coordinate evaluations per each by the placement below; continue the virtual residual selection of §3, using projection capacities and bounded exclusions. All selected slots avoid earlier ordinary packing and substitute pivots (already imposed coordinate conditions), U0 and V0. We may further avoid all ordinary packing reserve rows, all substitute rows when a fresh row is needed, and earlier chosen rows/cols as stated. The total selection count is fixed N_need, so the finite-forbidden capacity lemma supplies each required group. The actual graph incidences are then instantiated with these chosen fresh rows among reserves. For clarity distinguish the three exceptional owner types.

### (i) Private high-row exceptional HH owners

A private high row i is attached to a unique alt low col v0∈V_j and has p HH owners at distinct ordinary high cols. Its actual ineffective X_HL support U_v0 includes substitute row u_j. For EACH of its HH owners select C independent coordinates in this SAME row u_j, with fresh target col indices outside ALT,V0 and the bounded sets of earlier chosen cols (can make all such selected fresh cols globally distinct). Projection from the fresh full row outside the bounded forbidden columns stays sufficient by the finite-forbidden exact lemma, even after earlier selections. Many owners at the same u_j cause no issue because their allocated col sets are disjoint. Their ordinary high cols contain at most one HH owner.

Use their extra ineffective Y velocities only toward their assigned C fresh cols. Their actual HH detector will use the dominant X_HL polynomial at u_j. For a fixed HH owner, that polynomial's bracket R_e(z)=U−X_e E_d has degree p, nodal constant/top relation, and root τ_e. Generic other roots can be chosen via the free low-row product, as in prior HH proof. Varying each ineffective Y at its assigned v gives the genuine divisor span (z−ω) R_e S, with S from the degree-q nodal atom vanishing at τ_e. Actual transverse evaluation rank min(C,q−1)=C by the prior proof. Hence a square C×C detector rank-open exists for those selected slots, simultaneously with HL detector conditions sharing the same X_HL variables (finite intersection, not independent arbitrary prescribed U's).

### (ii) HH owner incident to a private high col j

Each such owner belongs to its own selected exceptional HH-only high row i, with precisely one private high-col neighbor. Choose C independent coordinates in the fixed dominant alt col v_j^*, with C distinct fresh full rows. Exclude all previously reserved ordinary HH rows, substitute rows, and earlier such fresh rows (bounded). Exact finite-forbidden column projection supplies this group. Add these C rows to the actual reserve set. Choose actual ineffective X motions for row i toward these same C rows only. Select a dominant row u_* among them.

The HH detector uses Y_LH of its private high col j at v_j^*. Its fixed nodal degree-q bracket S_e,v is generic; varying each ineffective X towards its selected low rows gives the symmetric true transverse determinant with rank min(C,p−1)=C. The actual root divisor argument is exactly the previous HH detector argument with axes exchanged: pick q−1 other roots and the extra ω independently using the low-col product and low-row product (no LL), add genuine curve labels to true W tangent. Nonempty local rank opens for different owners sharing the private col intersect with its single LH detector rank open.

The same exceptional high row i has p further HH owners in ordinary distinct high cols. For each, select C independent coordinates along its SAME dominant row u_*, with fresh target cols outside ALT,V0 and other bounded chosen cols. Use extra ineffective Y only toward those cols. For these owners the dominant fixed U_(i,u_*) gives local rank C as in (i). The common U variables giving all these ranks and the mixed private-col owner's rank may be chosen simultaneously by finite intersection. No ordinary HH owner shares these high rows or their high cols.

### (iii) Ordinary mixed-row HH owners

For each of the at most two ordinary mixed high rows, choose one fresh full low row u, add to reserves. For each of its HH owners (all ordinary distinct high cols), select C independent coordinates in that row with fresh target cols outside ALT,V0 and bounded excluded cols. Use extra ineffective X toward that u and extra ineffective Y toward those assigned cols, as in the ordinary HH detector. Their true local C×C rank opens are the same.

All row selections for distinct fixed-row groups may be made disjoint; all fresh target low-col selections can be taken distinct globally; special private-col groups share their prescribed dominant v_j^* only within that group but have distinct selected rows. Thus all selected coordinates are disjoint. Ordinary packing rows are disjoint from the new reserve rows. No selected coordinate falls in the base strips or in an earlier substitute slot. The actual graph of §2 can now be built with all reserved rows' no-HH-neighbor property. This property is important for strip eliminations, not just combinatorial convenience.

## 6. Multi-scale physical detector assembly (proposed exact argument)

Use the accepted ineffective polynomial theorem so ALL these extra actual motions leave curve-only compatibility T0 IDENTICALLY unchanged, even if one owner receives both A and B motions. Choose primary effective motions fixed. For a large positive scalar L set the following finite velocity scales (then later use one sufficiently small actual ε):
- Ordinary X_HL,Y_LH strip motions scale L^10.
- Private-high-row X_HL: its substitute row u_j scale L^13, other rows of U_v scale L^10.
- Private-high-col Y_LH: its dominant alt col v_j^* scale L^13, other cols of V_j scale L^10.
- Ordinary HH-only X,Y packing motions scale L^8.
- Exceptional new X,Y motions scale L^6, except the one dominant u_* of each special-high-col owner's exceptional row has X scale L^7.
Special-high-row HH owners use the already dominant X_HL (no new X); special-high-col HH owners use the already dominant Y_LH (no new Y at that col). Their other ordinary HH owners use their row's shared exceptional X, but its one dominant row is used for their selected slots. All additional Y motions of special/ordinary mixed exceptional owners are on assigned fresh cols in ordinary high cols.

### 6a. Eliminate first-order LH/HL detectors

The chosen true LH/HL first-order equations are supported at leading order on the exact selector sets of §4. Per-row and per-col local detector matrices are invertible on their strip positions. Private blocks have column scale L^13 or L^10 for their corresponding pivot coordinates; use the local block inverse plus diagonal scale normalization to get exact coordinate selectors in the limit. Ordinary blocks use L^10. Additional exceptional (L^6 or L^7) and packing (L^8) contributions are lower order than L^10, and primary contributions bounded. Thus normalized leading detector rows are all base strip selectors plus the ed selected substitute selectors. The special and ordinary supports are truly disjoint per coefficient row/col as shown in §4.

In a reserved low row outside U0, its LH detectors are particularly simple: its low-row neighbors are all ordinary high cols without HH, so NONE of the HH or exceptional B motions affect them. Its Y_LH supports V0; exact first-order LH detector matrix is L^10 times the invertible strip block, plus bounded primary terms. Hence its V0 strip coefficients may be eliminated with offstrip coefficients O(L^(−10)). At low cols V0, all HL owners are ordinary high rows (private ones only attached ALT), with X_HL support U0 scale10. Their outside-U0 first-order corrections from exceptional mixed rows can be scale6, primary bounded; no scale7 because those exceptional HH-only rows have no HL owners, and no scale8 for ordinary HH-only rows for the same reason. Thus normalized HL V0 rows have offstrip coefficients O(L^(−4)), supported at leading scale−4 only on the chosen reserve fresh rows of ordinary mixed owners. Those rows' LH V0 detector equations have precisely the stable form above. This two-step elimination is used for old strip×strip HH terms.

At a target ordinary low col outside ALT of a mixed exceptional HH owner, the HL detector coefficients off U0 can likewise have scale6 if that low col has a mixed ordinary high-row neighbor. To simplify the mixed-owner cross elimination, choose all such selected target cols distinct from the finitely many low-col HL neighbors of the ordinary mixed rows. The graph can enforce this AFTER slot selection: assign the one/two mixed rows' partial HL edges first to distinct safe ordinary low cols outside V0 and all such target cols (available at large width); then the remaining pure ordinary HL rows have full degree p+1, the remaining prescribed low-col degrees q or q−1, realize them cyclically after relabeling and connect among those full rows if their residual edge count ≥their vertex count−1. Add mixed rows attached to that main HL graph. These strengthened literal width gates may be required. Then the selected ordinary mixed HH target cols' HL outside-U0 corrections are bounded primary only. This makes the following scale eliminations exact without unknown leading correction.

### 6b. Ordinary HH-only packing

In ordinary HH-only row i, X_HL=0, and extra X packing scale8 toward its reserved u. Its ordinary col j has Y_LH support V0 scale10 and extra Y packing scale8 on allocated fresh cols. The scale18 HH transverse terms on (u,V0) are eliminated by the stable LH strip of this reserved row (inverse scale10, offstrip bounded), leaving at most scale8 terms outside. Primary combinations at most scale10. Normalize HH rows by L^16: exactly the chosen actual packing polynomial detector on its C allocated cells survives, as proved in the previous bounded-residual theorem. No exceptional new motions at these vertices.

### 6c. Special private high-row HH owners (type i)

Their row i has dominant X_HL scale13 into its substitute row u_j, others scale10 into U0\{u0}; ordinary high-col j of its HH owner has Y_LH V0 scale10 and fresh exceptional Y_E cols scale6. Desired dominant HH product scale19 in substitute row u_j and selected cols. The other U0 row contributions paired with Y_E have scale16 and vanish after normalization. Old strip×strip terms at u_j,V0 have scale23, eliminated by stable LH strip in reserve u_j (inverse scale10, bounded offstrip) leaving at most scale13. Others in U0,V0 scale20: eliminate by HL V0 pivot scale10, whose possible offstrip scale6 corrections lie on fresh reserve mixed rows ×V0, then eliminate those by stable LH scale10, leaving at most scale6 (primary scale10). Both lower than19. Primary ×any dominant strip at most13. Normalize by L^19 and the selected local true detector matrix: exactly coordinate selectors at the C assigned cells survive. No unwanted shared same-row contributions because fresh cols for different owners are disjoint and each ordinary high col has at most one HH owner.

### 6d. Private high-col HH owners (type ii, special owner in its exceptional HH-only row)

Their row i has no HL motion at all; X_E only toward its C selected fresh rows in the fixed dominant alt col v_j^*, with scales6 (one scale7). Its private high col j has Y_LH in alt V_j, dominant v_j^* scale13, others10. Desired mixed HH detector matrix on its C selected coordinates is the true local invertible C×C value matrix with column scales L^(13+6) or L^(13+7). Off-target alt cols have scale at most17, strictly below smallest desired scale19; primary combinations at most13. Invert the local matrix and its column factors, obtaining coordinate selectors with all off-target coefficients tending zero. No strip elimination needed; the fresh rows excluded all prior packing/substitute rows and U0, and v_j^* outside V0. The same row i's remaining ordinary HH owners use its existing X_E but distinct ordinary high-col Y_E targets. Their detector terms paired with Y_E scale6 are dominated by its single scale7 row u_*, giving desired scale13 on their fresh cols; other X_E rows give scale12 and vanish. Cross terms with their ordinary Y_LH V0 scale10 give up to17 on stable reserve LH pivots, eliminated with scale10 leaving at most7; primary ×strip at most10. Normalize by L^13. Thus all p remaining owners in this exceptional row give exactly their assigned C coordinate selectors, even though X motion variables are shared with its special owner. The nonzero local true determinant opens for all these owners were intersected in §5.

### 6e. Mixed ordinary HH owners (type iii)

Both endpoints use ordinary strip scales10 (X_HL U0, Y_LH V0). Extra X_E toward one fresh reserve row and Y_E toward fresh cols scale6. Desired scale12 at those coordinates. Old strip×strip scale20 on U0,V0 is eliminated by HL V0 pivots; offstrip scale6 terms supported on fresh reserve rows ×V0 eliminated by stable LH, leaving ≤10. Cross X_E×Y_LH scale16 at reserve row ×V0 eliminated by stable LH, leaving ≤6. Cross X_HL×Y_E scale16 on U0×selected cols eliminated by HL detectors there (selected cols avoid all mixed-row HL actual neighbors by the safe graph condition of §6a), leaving ≤6. Primary ×strip ≤10. Normalize L^12; exact assigned C detector slots survive. Different owners use disjoint fresh col sets and their high cols unique.

These order estimates describe ordinary invertible row eliminations at finite L, after first solving the selected LH/HL pivot blocks; the pivot blocks are block diagonal by affected row or col at leading scale and their inverse corrections are regular in 1/L. The specific potentially higher-order LH/HL corrections were accounted above: stable reserve LH has only bounded primary offstrip terms; HL V0 possible scale6 corrections lie only on fresh reserve row V0 cells and are eliminated by that stable LH, and selected mixed cols have no such extra correction by actual graph choice. Any higher inverse-product correction from these strip blocks acquires additional strictly negative powers given the same supports. An independent audit should verify this triangular elimination formally; it is the main remaining verification of this candidate.

All retained detector rows now tend, after invertible mixing/scaling, to coordinate selectors on their prescribed disjoint slots: original base strips plus ed substitutes, ordinary HH packed cells, and all exceptional HH assigned slots. The effective curve-only compatibility T0 remains exactly fixed at every L. The selected substitute and exceptional coordinate evaluations were chosen independent on its residual after base and ordinary HH pivots, by §3; hence the limiting combined leading matrix has rank hk+D0+C h0(p+1)+ed+C E_exc = hk+r C. At true lower slack Δ≥0 this is at most lm, and its kernel has exactly Δ dimensions. A nonzero combined minor persists for finite sufficiently large L.

At finite chosen L, apply actual dual analytic pivot elimination in the small deformation ε: full curve-only HH compatibility appears at order2, true LH/HL transverse at order1 (constant zero in those cells), true HH transverse at order2 (both baseline and first-order zero). The actual polynomial coefficient formulas, including genuine mixed owner derivative term, are proved in the earlier effective factorization; they give the necessary leading residual equations. Scale actual residual rows by ε^−1 or ε^−2 as appropriate, use the finite-L elimination, and take ε→0. The nonzero leading minor implies a genuine finite small-ε tangent rank ≥ Mab−lm+hk+rC = r(a+b+C). Unavoidable column upper bound gives equality, under all gates and if the detailed multi-scale verification above is accepted.

## 7. Exact remaining audit and limits

The proposed result is a FULL LOWER critical proof in this strict admitted regime, but is a candidate until independent audit confirms the combined multi-scale elimination, especially strip corrections at U0,V0 and finite-L inverse interaction. No claim is made of true upper critical (Δ≤0 requires adaptively stopping selections and handling any negative δ0 and graph gates), aspect endpoints where projection margins fail, M−2 degree-sum bands, disconnected cases, small p/q or arbitrary growing cores. The previously accepted bounded-deficit theorem is independent and remains valid even if this candidate fails. No Lean or numerical evidence asserted.