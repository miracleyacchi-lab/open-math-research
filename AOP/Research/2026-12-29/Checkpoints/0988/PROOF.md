# Actual two-axis mixed repair across many critical-rank phases with growing signed D-width differences

Mathematical proof candidate for independent audit. Uses independently established ordinary periodic perfect CP0953 Git803fdaa708072818d0340b22c46ac6760ba03f6f proof SHA4048fc09b149f32c8e6d85385a3892184edfbf248ea03774949ae236c8e89d84 and separately sealed actual two-stage no-active-spill residual theorem SHA4b614bece01dd586a1c1047eb843eaaedafd7db189587c28eaf341178248a92a. Previous ±2s near-perfect band SHA9b0114c05b6dd3f6a72d407f06da1129c0a6a3aeb45ea65e2a81cd3506dad2c3 required the continuous critical rank within 1 of an old perfect anchor. Here the genuine critical rank itself can drift through arbitrarily many phases from that anchor. No numerical rank sampling, Lean or universal AOP claim. Gate failure UNKNOWN.

## 1. General arithmetic setup and true critical ranks

Let W be any actual physical Segre base of at least two positive dimensions >=2, P their product, e=S_B=1+sum(dim−1) even >=8, a=(e−2)/2>=3; require P>=2e+1. Let d0=2P−2e+2, r0=e d0/2 denote the old actual perfect format W,d0,e (full and independent at r0 by CP0953). For an integer s>=1 and sign σ∈{−1,+1}, set d=d0+2σs, require d>=2. For the new original format W,d,e, actual affine tangent width S=d+2e−2=2(P+σs), and ambient N=deP. Define exact rational
\[
 \delta=\frac{e(e−1)s}{P+\sigma s},\qquad \frac{N}{S}=r0+\sigma\delta.
\]
Assume δ not integer when proving the two adjacent ranks below. Write v_f=floorδ, v_c=ceilδ. The current desired rank r=r0+σv for either v_f or v_c. Require 1<=v<=a for new construction; if v_f=0, the old perfect anchor transfers exactly for that side as in prior signed band (plus raw independence by inclusion, minus full by projection). No automatic inference at v>a, δ integer, or other invalid gates.

At chosen v, put
\[
 \ell=es-v,\quad H=d-\ell,\quad t=2e-2-v.
\]
Require ℓ,H>=0 (and exact r>=0). A binary D×E roster p_ij∈{0,1} will have ℓ SPECIAL rows occupancy R_s=a+1−σ, H NORMAL rows occupancy R_n=a+1. Choose β_j∈{0,1} with exactly v ones. Desired column counts C_j=P−e+1+σβ_j. These counts sum, from rows and columns, to true rank r: 
\[
 d(a+1)−\sigma\ell=\sum_j C_j=r0+\sigma v.
\]
For any such actual roster, true generic local raw columns are R_i+C_j+(e−2)p_ij, since each base own cell has at most one genuine ordinary point and independent generic incoming pure labels from actual Hamming neighbors. All local ranks simultaneously min(P,raw) on same physical core tuple. With α_i=1 special,0 normal:
\[
 k_{ij}=a−\sigma\alpha_i+\sigma\beta_j>0 \;\text{for occupied},\quad
 q_{ij}=a+\sigma\alpha_i−\sigma\beta_j>0 \;\text{for empty}.
\]
Therefore true K-only and Q-only signs exactly occupancy, with all positive k,q≤a+1. Each row's signed room (total Q minus total K) is normal −σv, special σt, by summing the raw counts. Global room exact N−rS = σ(tℓ−vH), and
\[
 vH-t\ell=2(P+\sigma s)(v-\delta).
\]
Thus at v=v_c the special-row sign needs consumption (fill all Q for plus, consume all K for minus), and at v=v_f the normal-row sign needs consumption (consume all K for plus, fill all Q for minus). Exactly these two cases constructed, not treating both as same raw sign.

## 2. Complete balanced groups with actual D-no-spill rates

One complete group contains v SPECIAL and t NORMAL rows. For σ=+ all its specials share occupied S0 of a columns; each normal has S0 plus one extra j outside S0. For σ=− all its specials share S0 of a+2 columns; each normal has S0 minus one removed j inside S0. Both allowed j sets size a+2. Distribute the t normal rows among those j with multiplicities at most a; possible since a(a+2)>=4a+1>=t (a>=3, v>=1). This is a fixed finite combinatorial template, independent of β locations, valid after every cyclic rotation of E columns.

Compare every normal row with every special in the same group. Their occupied supports differ exactly at one column j of that normal. For plus move one actual unit from normal's full extra (i,j) to special's deficient (i',j); for minus special's full removed (i,j) into normal's deficient (i',j). Each unit selects an actual INCOMING pure ordinary owner at a different E column of its SOURCE D row, in the shared S0 (or S0 minus j). It is absent from target central columns (distance2), and the physical D rate from source row i to destination row i' yields the corresponding actual outer product. Check all other blocks of that same rate: original initial supports are owner cell and other E-neighbor cells of source row; their corresponding D-target coordinates have matching occupancy except j. Both occupied => target Q=0, both empty => source K=0. Owner's own base tangent target is occupied. So rate has NO active spill into any other actual K→Q block, not just a sparse fictitious unit matrix.

For plus, each normal source extra sends v units to all v specials: original k=a+β_j>=a>=v and there are a distinct actual incoming owners at its shared S0 columns, choose v distinct. Each special target j receives multiplicity <=a≤a+1−β_j=q. Labels from distinct normal rows are distinct. For minus, every special source at a removed j sends at most a units (that group's multiplicity), capacity a+1−β_j>=a, and can choose distinct owners among a+1 shared S0\{j} columns. A single original owner may use DIFFERENT destination D coordinates for different removed-column/normal rows: these are distinct true rates on the same factor, and never use one rate twice as separate controls. Within each source cell choose distinct selected labels. Every normal target j receives v units from distinct special rows, capacity a+β_j>=v. Therefore actual source coefficient rows and recipient probes independent as in two-stage theorem. Normal row transfer total v, special total t, exactly ALL its signed imbalance. All complete group residual row rooms zero; local residual K/Q explicitly determined by selected literal rows/probes.

## 3. Partial groups and explicit remaining-row feasibility gates

**Consume special rows (v=v_c).** Write ℓ=q v + m, 0<=m<v. Use q full groups above. Each of m remaining special rows gets t NEW normal rows in its own group, one unit per pair (not v). The t extras/removals distributed with multiplicity≤a as above. Same no-active-spill and distinct-label capacities, special transfers its full t and each partial normal transfers 1≤v. All residual signed row rooms are either zero or normal sign −σ. Remaining unassigned normal row count
\[
 U=H-qt-mt.
\]
**Consume normal rows (v=v_f).** Write H=q t+h, 0<=h<t. Use q full groups. Every one of h remaining normal rows gets v NEW special rows in its own group, one unit per pair. They all have common S0 and compare normal's same extra/removal j. Plus normal source has v distinct incoming labels from S0; minus normal target sees v distinct labels from v physical special rows. Each partial special sends/receives just1≤t. Again no-active-spill. Each normal transfers full v; residual row rooms zero or special sign σ. Remaining unassigned special row count
\[
 U=\ell-qv-hv.
\]
There is no claim if there are too few rows (U negative). Below capacity gate U>=3(G_small+1) supplies all group rows and a genuinely nonempty residual row pool.

In either case write q=eQ+u, 0<=u<e. Among the q complete groups, use Q complete cycles of e copies of template under all cyclic E-column shifts. Each e-group cycle has exactly SAME occupancy count in every column, equal to total occupied entries in one full group, namely v R_s + t R_n. Those balanced group rows have a constant column contribution A. Use ANY rotated/unrotated remaining u full groups and partial groups as above; their combined row count
\[
 G_{\rm small}=\begin{cases}u(2e-2)+m(t+1)&\text{consume special},\\u(2e-2)+h(v+1)&\text{consume normal}.\end{cases}
\]
Their individual column counts B_j lie between0 and G_small. Impose concrete arithmetic gate
\[
 U\ge 3(G_{\rm small}+1). \tag{R}
\]
All groups disjoint and have correct selected row degrees; U remaining ungrouped rows all same degree R_* (normal a+1 for special consumption, or special a+1−σ for normal consumption). Needed residual column counts M_j=C_j−A−B_j. Their total equals U R_* from exact raw roster counts. Their range (max−min) ≤G_small+1 because C_j vary by at most1 and B_j between0 and G_small; A constant. Mean U R_*/e belongs to [3U/8,5U/8], since a<=R_*<=a+2 and a>=3. Under (R) its distance from both0 and U strictly exceeds G_small+1 (3*3/8=9/8). Hence each integer M_j lies in [0,U]. Fill remaining rows in exact cyclic assignment: each column j receives next M_j consecutive slots modulo U on list of ungrouped rows, continuing counter across columns. No row repeated within column; exactly U R_* total slots => every ungrouped actual row degree R_*. Thus exact binary roster exists with all column counts, for ANY eQ large, no giant finite layout required. No assertion that one uniform S0 over all groups can satisfy column totals; cycles remove this obstacle. The partial groups' true rates are preserved regardless of equality corrections in ungrouped rows because their no-spill pair comparison only involves the two fixed rows.

## 4. True localized D residual and E stage without excluding global first-label IDs

All selected first units across the constructed groups have genuine no-active-spill, the same real physical rate variables and actual owners. Labels unique within each source-selected list (as above), recipient probe lists distinct; counts within actual k,q. Distinct actual rates on the same owner to different D destinations allowed. Every selected recipient's private label actually absent from original center. By the no-spill theorem actual first control rank equals total units; its ker/coker decomposes over original cell with actual selected coefficient annihilators and quotient by selected projected probes. After special-consumption all residual rows have normal sign or zero, after normal-consumption all have special sign or zero. This is about true residual dimensions, not nominal row totals after an arbitrary D matrix.

Match remaining K and Q per row along E moves, consuming whichever desired side globally (all Q at upper, all K at lower). The fact every row has correct residual signed imbalance makes integer matching feasible on complete bipartite full-to-deficient cells within that row. For residual source g=(i,j), its actual outside-row private labels are occupied (i',j), i'≠i. Candidate count C_j−1 >= P−e−1≥2a+2 since P>=2e+1 and e=2a+2. Such label absent from every target (i,j'), j'≠j (distance2). Required second source units <=original k_g<=a+1. For each source, assign chosen units to their prescribed target one at a time, excluding labels already used at this source (at most a) AND the first-stage physical probe labels in that particular target (at most a+1). This forbids at most 2a+1, so a literal label exists every time. Labels from distinct source columns in the same D row are disjoint (different original E coordinate); together with greedy no-repeat, all actual second probes at any one target are pairwise distinct, and distinct from every first probe THERE. Within each source, first D selected incoming labels originate same D row and other E columns, while second E selected originate this E column and other D rows, automatically distinct. Thus union selected first/second deletion rows count<=original k and literal distinct; union target private probes count<=original q and literal distinct. The actual projected source rows on true first residual K and probes on true residual Q are independently valid by joint deletion/probe rank-open of prior theorem. This improves prior stronger unnecessary global exclusion of all first moved owner labels (which would fail at large drift). A label may appear as E private probe elsewhere or have moved D earlier, with one shared literal physical tuple; no duplication in a source/target where independence required.

For each individual D row, its selected actual E rates yield independent true outer products after first-stage projection; each rate affects exactly one designated active column block inside this row, and other D rows are different E-fibers. Nonempty rank-open intersection in same physical coordinates and all actual E rates makes simultaneous gain because E-control direct sum by original row. Now apply actual matrix Schur to Φ_D+ηΦ_E on true first-control residual K/Q, and then apply separate actual original physical τ deformation Schur. Both axes vary genuine factor coordinates, mixed order τ² terms not used; no assumption of generic relative orientation. Consuming all total K or Q as just matched proves target true expected rank at this v. In particular if both exact gates (R) hold for v_c and v_f (or inherited v_f=0), then ALL ordinary ranks of prescribed original format by whole point deletion/addition. Exact theorem is conditional on explicit arithmetic only (no unexplained local geometry assumptions).

## 5. Broad many-phase arithmetic corollary, all actual axes and width differences may grow

Here is a simple sufficient form of both (R) gates. Suppose stronger P>=100 e³, e even>=8, and δ's fractional part lies in [1/4,3/4], 1<=floorδ<ceilδ<=a. Then d>=2, ℓ>0, H>0 at both v: solve s=δ P/(e(e−1)−σδ), giving 0<s<=P/(2e−3)<P/2 since δ<=a<e/2. Thus H>=2P−2e+2−(e+2)s>=P−2e+2>0 and ℓ=es−v>=e−a>0; rank positive. At either critical the appropriate global excess/deficit is |vH−tℓ|=2(P+σs)|v−δ|>=P/4. For special-consumption,
\[
 U=\frac{vH-t\ell}{v}-m t(1-1/v)\ge \frac{P}{2e}-e^2,
\]
using v<=e/2,t<2e,m<v. For normal-consumption,
\[
 U=\frac{t\ell-vH}{t}-h v(1-1/t)\ge \frac{P}{8e}-e^2,
\]
using h<t<2e and v<=e/2. Both G_small<3e²: first remainder u(2e−2)<2e², and m(t+1)<e² or h(v+1)<e². P>=100e³ makes U>= (100/8−1)e²=11.5e² > 3(G_small+1). Both exact gates, genuine all-rank conclusion. This covers EVERY phase j+1/4<=δ<=j+3/4 for integer 1<=j<=a−1, not just individual sampled s. Number of phases grows with e. No proof of omitted small fractional neighborhoods or phases v>a; gate (R) still useful beyond this easy sufficient condition where verified.

For asymptotically all dimensions growing: take any fixed core count >=4 with all core dimensions h or h+1 adjusted for e even. For sufficiently large h, P>=100e³. For each j in [1,a−1], let δ*=j+1/2 and s*=δ*P/[e(e−1)−σδ*]. Take integer s=floor s*>=1. Since s*<P/2, δ'(s)=e(e−1)P/(P+σs)^2<=4e²/P<1/4 along [floor s*,s*], so actual δ retains fractional part [1/4,1/2]. Thus there are actual integer shifts in all these phases as h grows. For j=floor(a/2)=Θ(e), s=Θ(P/e) with growing absolute width gap (twice s), and true critical rank moves by Θ(e), not bounded distance from anchor. All genuine physical axes increase, minimum≥h. More generally core dimensions arbitrarily large or count growing, if exact gate passes. This is NOT a proof all widths or arbitrary AOP; it demonstrates broad all-rank simultaneous-under-drift family within actual geometry. Arithmetic diagnostics (compressed groups) not a finite basis of theorem. Original +/-2 and signed-band files untouched. All proofs not Lean. No H3 changes.
