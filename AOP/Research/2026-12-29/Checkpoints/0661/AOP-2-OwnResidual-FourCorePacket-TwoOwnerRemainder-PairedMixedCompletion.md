# Four-core underadvanced own packet: exact two-owner remainder with constant-B mixed probe

30 December 2026 JST. PAPER theorem, no Lean. Extends small isolated 4-core packet on h underadvanced owner columns with SAME t−1 killed directions, quotient a−t+1=m+3, total original p=mk+ρ, e=k−ρ−m≥0. True 4-core residual h(e+k−1) as established in previous source. Let q,n integers q≥2,n≥1,

    h=qn+2 ≤ e+1 ≤ k.

Then at total number h+q additional genuine probes, expected rank min(k(h+q), h(e+k−1)) is attained whenever EITHER
(i) q even, or
(ii) q odd with floor(h/2)≥q and e+1−h≥q².
No arbitrary all-q or all-h theorem claimed from this alone, but supports critical counts when the arithmetic matches.

## 1. True four-core decomposition and constant-B mixed probe

Use exact 4-core packet reduction from AOP-2-OwnResidual-CommonUnequalAdvanceSchedule-And-SmallFourCorePackets.md: after virtual x_j⊗b_j labels, m−1 whole A row kills, and r'=k−1−e e4⊗W radials, choose all x_i in 3-subspace span(e1,e2,e4), coordinates (γ_i,γ_i t_i,0,1), γ_i=1/g_i nonzero, t_i distinct. Own y_i=b_i. Cell i,j≠i has B_ij=T_i(e4,b_j) with normalized Loewner e2 ratio (g_i−g_j)/(t_j−t_i), and independent C_ij=T_i(e3,b_j). B rows in Q=W⊥ dim e+1, diag zero; C arbitrary offdiag. Q basis rows a_j with selected a_i coordinate e_i^*, variables V_ii=0, h e B variables.

Use h−1 true e3 probes with full-spark C weight matrix U_C. All selected-coordinate C vars killed, and one scalar along same full-support kernel c survives in each virtual coord j>h. Use ONE mixed probe A=e3+e4 (constant B component unlike previous e2+e3), C weights u0 with every entry nonzero and u0·c≠0. At each virtual coordinate solves its C scalar uniquely in terms of B, adding k−h independent rows; at selected coords produces the B constraint Σ_{i≠j} (u0)_i B_ij=0. Thus subsequent rank problem is ONLY B, with one extra selected-only CONSTANT output row per selected coordinate, and q full genuine e2 probes with free common weight matrix U q×h. Their literal B output rows are U diag_i((g_i−g_j)/(t_j−t_i)) (a_j(v_i))_i, diagonal omitted. Need B rank min(h e, q k+h), then combined rank k(h−1)+(k−h)+min(h e,qk+h)=declared.

## 2. Actual pair classes and complete base selected coordinates

Partition h owners into disjoint pairs, and one singleton if h odd. Assign g_i common within each pair, distinct nonzero between classes including singleton. All t_i distinct so true e4 normalization nonzero.

For selected coordinate l in a pair Γ, its q e2 output equations have zero on the other same-pair owner but nonzero Loewner factors on complementary h−2=qn owners. Add n−1 virtual rows a_j=e_l^*, g_j=g_Γ, t_j legal distinct. Together n Cauchy row blocks (q equations each) generically kill exactly the qn complement variables in that coordinate, using same generic U (partition-owner Cauchy determinant witnesses). The extra mixed constant row u0 then kills its single remaining same-pair scalar with nonzero u0 component. Thus all h−1 variables in this selected coordinate killed by the q+1 selected rows and (n−1) virtual q-blocks, all independent including every prefix.

For singleton selected l, complement h−1=qn+1 owner variables. q e2 selected plus n−1 virtual rows a=e_l^*, g=g_l, distinct nodes give qn independent Cauchy equations, and extra constant selected row u0 completes full rank generically. Explicit nonempty open witness: pick one complementary owner coordinate ignored by U, partition remaining qn into q n-subsets each U row supported on that subset, Cauchy subblocks invertible; set u0 nonzero on ignored coordinate. Then generic U,u0 give combined qn+1 rank. This rank-open meets all pair complement stack opens, U full-spark, u0 nonzero entries and u0·c≠0 from C stage in SAME parameter product (u0 chosen jointly with U, previously fixed generic U_C). So singleton selected variables fully killed if present. No small generic kernel remains.

Every unselected coord l>h is assigned to one of the full pair classes Γ (counts MΓ choose later). Add n true virtual rows a=e_l^*, g=g_Γ, distinct t. They kill complementary h−2=qn variables by exact square Cauchy stack; leave two same-pair variables. Thus after all selected/virtual base stages the B residual is precisely direct 2-variable owner classes across assigned unselected coordinates, no selected variables. Each pair has MΓ variables per owner. Total residual 2E0, E0=e+1−h. This residual coordinate space is FIXED whenever all the above base ranks hold. Base additional virtual count n(e+1)−h. Total base B rows qn(e+1)+h, all independent, including prefix (each selected block has q+1 rows; each extra virtual q rows).

## 3. Exact final residual for even q

Let q even, c=q/2. Assign E0 unselected coords cyclically to pairs, so MΓ balanced differ by at most1. Number pairs≥c because h=qn+2, h even. Schedule each pair for MΓ activations by consecutive cyclic list with correct balanced multiplicities, take c distinct pairs per virtual row (last partial). For each activation row choose a_j supported on disjoint coordinate sets assigned to active pairs, with arbitrary coefficients separately on each; g_j nonzero distinct from all class values, t_j legal distinct. Because 2 times number active pairs≤q, U columns for active owners are independent, and Loewner scalar factors nonzero; the q equations equivalent to one scalar equation per active owner. Coefficients generic in the MΓ coordinates of each active pair, across MΓ activations, give independent rows for every prefix and saturate. Thus each full activation row gives q independent equations, final partial saturates. Count ceil(2E0/q) further virtual rows.

## 4. Exact final residual for odd q with stated ample gate

Now q odd, at least q full pairs, E0≥q². Apply the audited integer cyclic-load proof with pair width r=2, g=gcd(q,2)=1, Q0=q,R0=2, but **no baseline weight r−1** here: pair demand=MΓ, sum T=E0. Assign pairs to consecutive two-output arcs with every starting offset represented and balanced multiplicity; integer cycle difference solution yields aggregated W_a≥0 (range≤q, mean E0/q≥q) whose arc loads balanced floor/ceil(2E0/q). Distribute demands MΓ accordingly, assign all unselected coordinate labels to these classes with these counts. Choose special coordinate U^0 mapping each pair's two owners onto its assigned two distinct output rows.

For any J remaining virtual rows take g_j=g_* distinct from all classes, t_j=L τ_j with distinct nonzero τ and L→∞, and coefficient a_j on each pair's coordinate pool scaled by t_j/(g_Γ−g_*). The literal Loewner factors converge to1 within that pool after this scaling. Each output row now has coefficient matrix on its assigned pair-owner scalar variables of dimension equal to its integer load; per-row generic rank min(J,load) from independently free pair-coordinate arrays (different output rows share arrays but their finite individual rank opens meet). Balanced loads give total rank min(qJ,2E0). Finite large L preserves a nonzero minor at U^0. Since base residual coordinate structure fixed whenever base ranks true, this final determinant is a nonempty open in SAME U,u0 as base/singleton determinant opens. Intersect; no claim U^0 itself simultaneously base-generic. This yields actual physical completion even for q odd under the stated gate, and handles odd h singleton since all selected coords, including singleton, already killed in base.

## 5. Count, exact B and combined rank, actual Q rank

For either case, if only prefix of base virtual rows available, selected q+1 rows per coord and each further q-block independent; if base complete, remaining residual rank as above. Number of virtual rows needed to saturate B is

    n(e+1)−h + ceil(2(e+1−h)/q)
      = ceil(h(e−1)/q)−h,

using h=qn+2. At given available k−h virtual rows, either full B rank or all selected+virtual rows independent, giving min(he,qk+h). This includes row-sign prefix ending inside base. As in earlier exact three-core packet sources, if the special row-sign witness has Q basis rank deficient because only some coord directions used, retain its nonzero maximal coefficient-matrix minor on all actual free virtual a_j at fixed selected a_i, then intersect with full Q rank/nonzero-row opens (k≥e+1). Actual B model then is the true Q/W radial construction. Mixed-probe C elimination unaffected; u0 total B/C choices common as above. All factors nonzero and distinct t retained.

Thus the declared combined rank is attained for actual h+q probes. No unrestricted q or h theorem, no combined central full parent or arbitrary 4-core groups. The exact remainder2 proof exploits one mixed-selected constant row filling each same-pair scalar. For class size r>2, those constant selected equations induce coupled column constraints and simple per-class activation is insufficient; that case remains separate.
