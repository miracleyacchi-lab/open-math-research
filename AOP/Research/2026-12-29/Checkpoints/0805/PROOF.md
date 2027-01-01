
# Skew upper room-one family: genuine three-edge receiver and singleton gate

Mathematical proof proposed for independent audit, not Lean, not a full skew-family proof. This proves the actual local generic ranks of a new packet arrangement for the R=-1 family, and reduces the upper-critical theorem to one explicit joint physical donor-owner map. The missing joint transfer is not inferred from packet arithmetic, individual map ranks, or the previously closed square-ish uniform R=+1 family.

## 1. Exact arithmetic and packet decomposition

Parameterize the previously audited R=-1 obstruction family by t=5k-1, k>=1:
    (a,b,c,d)=(25k-6,210k-41,240k-49,275k-56).
Use fourth axis d for split labels, core W=A⊗B⊗C dim M=abc, G=a+b+c-3=475k-99, affine full tangent dimension D=d+G=750k-155. Put
    h=1680k²-727k+77,
    e=209k-43,
    q=361k-76,
    g=G-q=114k-23,
    r=d h+e.
The identities M=hD+e+q and d q-G e=-1 are direct polynomial identities (expand a,b,c). Therefore N=dM satisfies N-rD=-1, so r is upper critical. H=M-r=hG+q. Here 0<e<d. The pure same-sign first split is blocked on all four axes as in CP0754.

A largest-axis cut u=2d-G=15t+2 is proper and its population l=2r-H has room uH-G l=-2, using dH-Gr=-1. The complement's room is +1. This is an arithmetic one-loss specialization, not by itself a rank witness.

Instead, use basis slots on d-axis; each receives h ordinary sites. Partition the slots into
    p=d-e=66k-13 receiver paths of three edges (four vertices each),
    m=d-4p=11k-4 donor singleton slots.
Use three additional edge sites per receiver and one additional site per donor, with actual path label e_i-e_(i+1) or donor singleton label e_v. The exact extra count is 3p+m=e and slot count4p+m=d. With S span of all r pure core points and Wbar=W/S (dim H), the h ordinary projected core tangents at each basis slot should span hG, leaving Q_v dim q. This is addressed by actual rank-open witnesses below. A receiver path with injective actual extra map from 3G columns into 4q rows has cokernel
    c_* = 4q-3G = q-3g = 19k-7.
A donor singleton whose additional site projects onto Q_v has actual all-owner domain onto Wbar with kernel g. Then
    m g = p c_* + 1,
and p=6m+11, 6c_*=g-19. This distinguishes a potential first group of six receivers per donor, leaving 19 kernel dimensions per donor, then 11 final receiver blocks with domain-excess one. These are exact dimension identities; actual multi-donor joint transfer remains open.

## 2. A real typed local parameter variety for the core ranks

We give local rank witnesses for k>=4. Each witness may involve one three-edge receiver or one donor singleton; in fact its neutral/simple capacity proof allows up to 25 local ordinary slots (e.g. one donor with six three-edge receivers =25 slots), with corresponding local extras up to 19. We do NOT specialize all d slots simultaneously. Other original labelled core points are neutral/simple for the local test.

Split the physical third core factor C as C0 of dimension1, plus 60k-14 separate E-blocks of dimension4 and one E-block of dimension6. Let B_count=60k-13 be total E-block number. Their dims add to c-1=240k-50. Put the h ordinary sites of EACH relevant slot in E-blocks with own counts h_b=28k-6 except for 3k+1 blocks with h_b=28k-7. Sum exactly h. No ordinary site needs own C mark in C0. Denote block width w_b ∈{4,6}. For each block b prescribe q_b=w_b-1. The sum of all q_b is 180k-37. Define
    q0=q−sum_b q_b=181k−39,
    L0=a+b_core−2=235k−49,
    g0=L0−q0=54k−10,
    H0=h+q0=1680k²−546k+38.
Here b_core denotes the dimension b=210k−41, not a block index. The C0 three-edge path cokernel q0-3g0=19k-9.

Choose reserved sets R_A of 2k indices in A, R_B of B_count=60k-13 in B. Their complements N_A,N_B have sizes 23k−6, 150k−28. For every E-block pick target scalar cell (r_b,s_b) with r_b∈R_A cyclically assigned (at most30 blocks per row), s_b∈R_B distinct for all blocks. We allow repeated target row indices but never repeated target columns. Fix the following label types for ordinary sites in E_b at each local slot:
- n_A=ceil(h_b/2) A-type, one designated special. A supported in N_A, B_{s_b}=0 for nonspecial, B_{s_b}≠0 for special.
- n_B=h_b−n_A B-type, B supported in N_B, A_{r_b}=0.
Thus every ordinary AB radial product vanishes on the entire reserved rectangle R_A×R_B (regardless of its own target). In E_b both A_{r_b}=0 for all local marks and B_{s_b}=0 for all nonspecial marks. Local extras lie in C0 with AB initially free, later require nonzero coefficients at ALL target cells (separately dense open; possible even with repeated target rows). There are no additional f restrictions in this local gate. Off-local marks are neutral/simple labels below. This defines one irreducible product of linear/open point spaces, all nonzero factor vectors.

Write n0=ab-H0 for the C0 radial label population, and for E_b
    n_b^rad = w_b*(ab−h) − (a+b−3)*h_b − (w_b−1).
Their sum n0+sum n_b^rad is abc-h(a+b+c-3)-q = M-hG-q = r. C0 has T local extras (T=3 for one receiver,1 for singleton, or T≤19 for combination of up to six receiver paths plus singleton), plus n0-T neutral simple labels with unrestricted AB. For v local ordinary slots (v≤25), each E_b has v*h_b ordinary labels and n_b^rad-v*h_b neutral labels, of which
    n_last = w_b(b-1)−(h_b−1)
have A=e_(r_b), B in the B-coordinate hyperplane B_(s_b)=0; all other neutral labels in E_b have A in the A-coordinate hyperplane A_(r_b)=0, B unrestricted, and C in E_b. No typed restriction on these E_b neutral labels elsewhere. The counts suffice: n_b^rad is minimized at w_b=4 and h_b=28k−6, giving 7700k²−3422k+373. Subtract v*h_b≤25*28k and n_last≤6b≤1260k, the remainder positive for k>=4. Also n0-T>0. Thus all populations physically accounted for, without imaginary labels.

## 3. Actual independent own-plus-aux tangent geometry in one E-block

Fix one E_b of width w=4 or6, one slot, target (r,s) with r in reserved A rows and s in reserved B cols. Choose own local coordinate matching of ALL a−1 A rows except r to different B columns in N_B. Use a−1 nonspecial ordinary matched points. Each has its own E line. Reserved A rows use B-type; all N_A rows can use either type. Need additional own points
    u_b=h_b-(a−1) ∈ {3k,3k+1}.
Choose u_b pairwise disjoint pairs of N_A support rows (2u_b≤6k+2<|N_A|=23k−6), and one fresh B coordinate column per pair, disjoint from the matching and other fresh cols. The designated single special uses B=f_s at the target reserved column; all other fresh columns lie in N_B. Available distinct nonreserved B columns plentiful (a−1+u_b−1≤28k−7<150k−28). The additional points use A=e_u+e_v on their support pair and all are A-type. The type allocation is feasible: n_B≥14k−4≥2k−1 required reserved A rows; n_A−u_b nonnegative and ≤|N_A|, so the remaining matched N_A rows fill the A/B quotas exactly. B entries of all nonspecial own points avoid s. A entries of all own points avoid r. Choose own E marks with any four distinct ones independent, possible in w>=4.

### 3.1 Own tangent independence
The a−1 coordinate matching own tangent spaces are independent by the cell formula: full E at each own cell and row/col owner lines at every offmatch cell (one or two independent lines, or none). Add the u_b noncoordinate own points successively. For its fresh B column and support pair, previous row-owner lines at the two support rows are distinct, and previous noncoordinate support pairs are disjoint. Mod the new E line ell, E⊗(e_u+e_v) in that column meets the two prior row projected lines only in zero because the two prior lines and ell are independent. Thus any intersection would have its whole fresh-column vector in direction ell. But at every other A row in that column the previous span is contained in its row line plus at most one previous extra B-direction line (support pairs disjoint), independent with ell; at new support rows it is just row lines. So this entire vector intersection is zero. This proves independence of the new tangent's fresh-column piece E⊗(e_u+e_v)+ell⊗A.

In any other B column, the new B derivative is ell⊗(e_u+e_v). At least one support row is off the coordinate matching cell (a single match in a column). If the column is an earlier fresh column, its full E⊗other support pair is disjoint in rows; its A variation contributes only that earlier E line at our rows. At any remaining column, older noncoordinate B-direction pairs disjoint from ours. Hence at least one support row sees at most its row owner line and at most one column owner line (matching column or previous fresh column, not both), with ell independent of them. The B derivative adds one independent dimension in that column. Different columns separate. This proves all own tangents independent, with true rank h_b(a+b+w−2).

The entire own span at target (r,s) is the designated special's one E line, since all nonspecial A_r=B_s=0 and A of special nonreserved. On row r excluding col s, there are precisely h_b−1 old own E lines at distinct matched or fresh nonreserved columns, from the respective A-direction columns. There is no other row-r contribution (all own A marks avoid r).

### 3.2 Auxiliary physical E fibers via disjoint pairs
Exclude ALL support rows of the u_b noncoordinate extra-own points from N_A for auxiliary tiling, and all their fresh B columns from N_B. Target r,s already excluded. This means every prior noncoordinate own B tangent support is in omitted rows, and its A/E directions in omitted column; no such tangent affects any tile. Remaining paired groups counts:
    x = floor((|N_A|-2u_b)/2) >= (17k−9)/2,
    y = floor((|N_B|-(u_b−1))/2) >= (147k−29)/2,
    z = floor((2k−1)/2)=k−1 (other reserved A rows),
    wR = (60k−14)/2=30k−7 (other reserved B cols).
As before use exclusive A (N_A row pair×R_B col pair), exclusive B (R_A row pair×N_B col pair), and shared N_A×N_B tiles.

A tile sees only the usual coordinate matching E owner lines of its two rows and two cols, at most four distinct, independent; missing owners fine. Full matching cells add full E. For no matched cells, two actual pure products (1,1)×(1,1) and (1,2)×(1,2) are independent after quotient on each E component: if one row or col removed, the two remaining factors independent, and otherwise both independent in full tile. For one matched cell, one all-nonzero product suffices: its matching owner's line leaves the opposite cell, any other owner line leaves an unmatched cell, and remaining E directions also have unmatched cells. With two matched cells place none. Thus true whole-E-fiber capacity ≥2−number_matches per tile, with actual identical pure AB products across E components. Disjoint tiles give independent supports.

A-exclusive tiles have NO matching cells (all matching B columns in N_B), so capacity c_A≥2 x wR≥510k²−389k+63. B-exclusive capacity c_B≥2 z y−2z≥147k²−178k+31. Shared capacity c_S≥2 x y−(23k−6)≥(2499k²−1862k+261)/2 (we use the weaker bound subtracting at most23k matching cells). For outside ordinary labels from other E blocks in this slot, A-type can use A/shared tiles, B-type B/shared. Each label forbids only one reserved column pair or row pair (its own target index), or none. A-special can first use its forbidden-coordinate-zero closure then perturb its own different B_target nonzero at the end; valid rank-open move preserving A in N_A and not introducing current target column s.

We claim all exclusive positions can be allocated to actual labels of their type by Hall. Outside population of each type ≥(60k−14)(14k−4) =840k²−436k+56. Total available positions of each type are at most 2 x wR or 2zy, respectively ≤510k² or147k², since x≤(17k−6)/2, y≤(147k−27)/2. These are below the respective type population for k>=4. A subset of positions involving at least two reserved pairs has all labels as neighbors, because each label forbids at most one pair. A subset within one reserved col pair forbids at most 2 blocks (target B cols unique), excluding ≤2(14k−3) labels, and has at most2x≤17k positions; allowed population sufficient. For a reserved row pair, each row repeated at most30 blocks, so excludes at most60 blocks or 60(14k−3) labels. Hence allowed labels ≥840k²−1276k+236, greater than per-pair positions 2y≤147k for k>=4. All Hall inequalities hold. Choose enough of these allocations to reach the displayed exclusive lower guarantees.

Total outside count h−h_b≤1680k²−755k+84. After the exclusive guarantees, remaining shared positions needed ≤1023k²−188k−10. This is below the shared capacity because the difference lower bound is (453/2)k²−743k+140.5>0 for k>=4. Assign remaining labels freely within shared positions (both types allow N_A×N_B). Each whole E auxiliary fiber is independent modulo own tangents and prior fibers by tile computation. Thus T rank is h_b(a+b+w−2)+w(h−h_b)=w h+(a+b−2)h_b.

### 3.3 All other-slot ordinary simple and neutral completion
In the shared tile region, with w=4 the quotient before shared aux has at least 2 dimensions per offmatched cell and loses at most 2 per full matching cell. Total shared cells 4xy≥(17k−9)(147k−29), at most23k matched cells. After putting ≤1023k²−188k−10 independent whole E4 fibers, remaining quotient dimension ≥
    2(17k−9)(147k−29)−2*23k−4(1023k²−188k−10)
     =906k²−2926k+562.
For w=6 the dimension increases at least by 2 times (shared cell count minus matching cells minus used fibers), nonnegative because the whole-fiber count does not exceed the proved capacity. The displayed lower bound exceeds 24 h_b ≤672k for k>=4: difference 906k²−3598k+562 positive at4 and increasing. Thus even for up to25 local slots, all other local ordinary labels (simple here) in E_b can be added independently via pure products supported in shared tiles INCLUDING those with remaining residual capacity after aux. The tilewise quotient is actual and pure products span its residual; both types permitted in N_A×N_B. Other-slot designated special labels initially zero in B_s, perturb them afterward within A_N to B_s nonzero while preserving rank. This is within common allowed closure and introduces no target scalar reserved cell. Auxiliary special perturbations B_(own different target) also preserve reserved scalar avoidance, because A-type A_N.

Row-r, B0 prior span contains exactly h_b−1 distinct E lines as in own proof; all auxiliary and other-slot simple coordinate witness points are in A0. Therefore the n_last row neutrals fill its nonreserved complement by simple pure spanning, as before. Remaining A0-neutral labels then fill that sector exactly. Total rank after adding n_b^rad−h_b simple points to T is
    w h+(a+b−2)h_b+n_b^rad−h_b = w a b-(w−1).
The own radials are independent, additional simple points were chosen independently modulo T, hence S_b independent. Moreover at target (r,s), universally on the constrained parameter space all ordinary nonspecial, auxiliary AB radials and neutral labels avoid this cell; special own A_r replacement supplies its single E line, own special AB radial zero there. Therefore the actual quotient is exactly E/ell at the specified target scalar cell (all other cells are filled). This is stronger than dimension count.

All these rank witnesses for each slot and E_b share the same fixed label type and neutral constraints; a separate coordinate choice per rank-open is legitimate. Each special required nonzero own coordinate can be intersected afterward by density, as before.

## 4. Actual C0 local three-edge path and singleton witnesses

The C0 extra marks lie in A⊗B with C mark on its physical one-dimensional factor. The actual remaining matrix tangent after radial has L0=a+b−2 column directions. Choose distinct nonreserved rows and distinct nonreserved cols for all T local extra centers, pairing them (not diagonal if A/B index sets differ). T≤19 and k>=4, so sufficient N_A and N_B marks. Each star consists of its center row and column, excluding radial center. Distinct centers share exactly two cross cells; no triple intersection. Every star avoids R_A×R_B. Retain all stars, and the B_count special designated cells (u,s_b) with fixed u∈N_A not any center row. These cells distinct (s_b unique), outside stars. The total ≤T L0+B_count≤19(235k−49)+(60k−13)<H0 for k>=4. Fill retained set to H0 using arbitrary N_A×N_B cells excluding the T centers; capacity
    |N_A||N_B|-T≥(23k−6)(150k−28)-19
    =3450k²−1544k+149 > H0.
The complement coordinate cells are exactly T local extra-center radials plus n0-T neutral simple C0 radials, hence actual independent S0. All local extra stars survive modulo S0.

For any three-edge receiver path use its 3 centers and allocate edge j=1,2,3 columns left
    q0-(j−1)g0,
right j g0.
Their sum L0, both ≥2. This gives q0 matched cells at first and interior vertices and 3g0 at terminal. Avoid adjacent-star row collisions by reserving each edge's two cells in common with preceding edge to its RIGHT endpoint and the two with following edge to LEFT; pairs distinct, capacities allow. Remaining unassigned cells, even overlaps with nonadjacent edges, can be distributed freely because those edges have no shared vertex. On matched rows a perfect matching of all 3L0 actual column variables is obtained. Per-coordinate incidence graph is alternating path forest, so no alternative perfect matching: determinant ±1. At terminal add q0−3g0=19k−9 retained N_A×N_B cells outside all stars and designated locations; ample such filler since H0−T L0−B_count large. These actual added coordinate rows are zero on all receiver C0 columns. Thus its C0 path injective with exactly 19k−9 coker directions. For any local donor singleton choose its q0 retained quotient rows as a subset of its own source star; it then projects onto q0 (no additional coker), since q0<L0.

Realize every local chosen q0-row quotient by filling its retained complement with the h actual ordinary AB directional fibers of that slot's E_b-labelled owners. First assign designated special E_b label to (u,s_b), valid A_N and B_target nonzero. All designated cells outside all chosen quotient rows. Other exclusive N_A×R_B cells at most T*B_count≤19(60k−13), assign to compatible A-type nonspecial labels (forbids at most one owning block, ≤14k−3 labels). Other exclusive R_A×N_B cells at most 2k T≤38k, assign B-type nonspecial with own target row forbidden; each such row has ≤30 owning blocks, excludes ≤30(14k−3). Both types have population of nonspecial labels ≥(60k−13)(14k−4)=840k²−422k+52 (for A subtract its special per block; ceil(h_b/2)-1≥14k−4). This dominates the one-forbidden-block +19 B_count previous assignments or30-block+38k budgets for k>=4. Greedy feasible; remaining cells N_A×N_B accept all labels. Number precisely h=H0−q0. Thus no fictitious freedom of selecting quotient rows; the declared ordinary labels with fixed types realize them. The E-block factors may be arbitrary allowed in this C0 witness.

The C0 coordinate witness has some zero extra reserved coefficients, but actual extra AB factors were unrestricted, so their all-target nonzero coefficients form dense nonempty open, to be intersected with the actual C0 rank opens. All above E_b local rank opens occur on the same constrained irreducible parameter product, and their special line variables are free. In each E4 require any four receiver special lines independent; in E6 require four independent. At nonzero extra reserved coefficient, the actual E_b source or edge fiber maps to E_b/ell_v by common scalar times the vector, scalar can be absorbed in that fiber's columns. Thus the three-edge path kernel is exactly the relation space among four vertex E lines (telescoping, same line-relation proof as in the previous uniform family). Four independent lines imply injective. For E4 source12 rows12 iso; E6 source18 rows20 gives coker2. A singleton source maps onto E_b/ell dimension w_b−1. Extra physical E fibers survive modulo S_b: each source/edge radial AB reserved coefficient nonzero and S_b radials vanish there, so no hidden domain loss. C0 tangent survives modulo S0 by retained stars, and extends by rank-open as well.

At a common tuple in this irreducible constrained product, all local S and ordinary ranks attain required dimensions, with each projected core tangent full width G. Actual core tangent directions split into direct C0/E_b sectors because all marks own C-coordinate in one direct summand. The actual three-edge receiver map is injective with total coker (19k−9)+2=19k−7; the actual donor singleton's extra projection onto q0+sum (w_b−1)=q. These are column-rank/combined rank-open conditions in the full unrestricted space of all r labelled core points, since the base S and ordinary ranks have their maxima at the witness. Therefore each such condition is nonempty and the separate witnesses for any chosen receiver/donor groups can all intersect after lifting to unrestricted space. No simultaneous specialized C-sector assignment of all d slots is required.

This proves the promised first local geometric gate for k>=4. The optional local v≤25 setup may be useful for the first six-receiver donor packet transfer, but this proof makes no claim of the corresponding joint transfer or compatible extra f functionals.

## 5. Exact remaining physical rank and sufficient packet conditions

Return to the full d-slot packet decomposition of Section 1 on a common generic actual core data. The full affine tangent span contains d-axis tensor S. Mod it, each receiver's four slots ordinary images and three extra edges fill all but its cokernel C_i dim c_*=19k−7; each singleton donor (h ordinary sites + one extra) fills its slot Wbar with kernel K_v dim g=114k−23 in the source domain direct sum of its actual projected core tangent spaces. Let each donor owner be any actual mark from that singleton, ordinary or extra, and write a kernel relation as (z_l) in their projected spaces. Change its split-axis label from e_donor to e_donor + sum independent receiver slot coefficients λ_(v,l,i,α) e_(i,α). Its split-axis replacement fibers remain in fixed d-axis tensor S; after receiver images quotient, its remaining map sends an actual kernel tuple to the actual coefficient-weighted projection of z_l at that receiver slot's cokernel. The donor slot components remain the same onto Wbar maps since each owner retains e_donor. Let Φ:direct_sum K_v -> direct_sum C_i be the resulting single global linear map. Rank-nullity exactly gives full tangent rank
    N − p c_* + rank Φ.
Thus the upper-critical problem is equivalent, in this physical move family, to surjectivity of this actual Φ.

One possible sufficient hierarchy: allocate six receivers to each donor (p=6m+11), prove local surjectivity of its genuine physical owner map K_v -> direct_sum of those six C_i. This leaves a donor kernel of dimension g−6 c_*=19. Then show the remaining 11 receiver cokernels are jointly spanned by actual moves from these restricted donor kernels: their source dimension19m and target11 c_* differ by only1. No same-sign arithmetic or individual receiver/local dimension check proves either joint assertion. It may be advantageous to use multiple scalar constraints/tilts, or a small-constant-19 final packet witness, but neither is established here. The prior uniform R=+1 single source/single receiver theorem has different quotient dimensions and types, so cannot be applied unchanged.

If upper-critical actual full rank were reached, lower critical follows WITHOUT another independent numerical problem: rD=N+1, so the complete affine tangent matrix at r points (using one radial and independent coordinate replacement tangent chart per mark) has exactly one kernel line. At least one point's column block has a nonzero component of that line. Removing all columns of that chosen point kills the entire dependency (any relation among remaining columns extends by zeros to the original kernel), hence (r−1) full tangent blocks independent. Then all ranks follow by deletion/addition. This is conditional on actual full upper rank, not asserted at present.

Scope summary: exact arithmetic packet reduction for all k>=1; actual receiver three-path injectivity and singleton onto rank witnesses for k>=4; physical joint-transfer surjectivity remains unresolved even in k>=4. The k1..3 local gates not covered by these conservative capacities. No proof of skew full family nondefectivity, no global AOP claim, and no Lean.

