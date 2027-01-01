# Exact direct D/E split of occupied-source coefficients, and a nonperfect ordinary odd-minimum family

2027-01-01 JST. New actual three-factor physical derivative refinement for one-factor W core and binary occupancy grid. Gives true lower AND upper adjacent ranks of a nonperfect infinite family with arbitrary-large odd minimum, independently of any PAPER ceiling. Unlike earlier CP0969 two-stage theorem no residual first-kernel alignment needed here: genuine K specialized source coordinates already split into disjoint row-neighbor and column-neighbor families. No arbitrary independent block-control assumption, no finite rank sweep, no Lean or H3 changes. Earlier known format overlaps retained.

## 1. Exact physical derivative simplification for one vector core factor

Actual vector spaces W of width P, D-factor width d, E-factor width e. Specialize genuine ordinary marks at a binary occupancy of d×e coordinate cells, one mark in each occupied (i,j), actual nonzero core vector y_{ij}∈W separately generic. Let R_i row occupancy, C_j column occupancy. Assume every EMPTY cell has R_i+C_j<=P. Its exact actual central tangent span is sum of R_i+C_j distinct incoming pure core vectors, rank those counts by generic W spanning, coker Q_{ij} dim q_{ij}=P−R_i−C_j, no kernel. An occupied cell g=(i,j) has full base W tangent (since one vector factor) plus exactly R_i−1 incoming same-row labels from other E cols (full E variation), and C_j−1 incoming same-column labels from other D rows (full D variation). Thus actual central rank P, kernel K_g dimension k_g=R_i+C_j−2. Its projection onto ALL incoming pure coefficient coordinates is a literal linear isomorphism: given any incoming coefficients, choose the own full W tangent contribution to be the negative of their actual W-vector sum. No source arbitrary quotient orientation. All central ranks simultaneously actual generic on one W-owner product.

Consequently K_g=L_g⊕M_g in these actual coordinates, L_g same-row incoming coefficient space dim R_i−1, M_g same-column incoming dim C_j−1. For D motion, let λ_{p,i'} be actual displacement coefficient to D destination i' of owner p initially at row i. For source occupied g=(i,j), target empty h=(i',j), i'≠i, the true first-order K_g→Q_h:
  on same-row incoming coefficient a_p, p=(i,k),k≠j,
       a_p (λ_{p,i'}−λ_{g,i'}) [y_p]_{Q_h};
  on every same-column incoming coefficient, ZERO.
Proof: actual D motion of same-row owner changes its E-direction replacement column in g to same replacement at h, λ_p y_p. Actual own full W base tangent columns move with λ_g to h; on K_g their core vector equals −sum of all incoming coefficient-weighted y_p, explaining MINUS λ_g terms. Incoming same-column labels arose by D-coordinate replacement columns, fixed in the unchanged affine pivot chart, so do NOT gain own D derivative. But each such same-column label is in target empty cell central span (indeed all owners of column j other than i' are its incoming labels), so its term from own −λ_g contribution projects zero. This proves the exact rate DIFFERENCE formula in the true quotient, for any common core W-vector data. Own radial/every other W basis included in full base tangent, no missing raw directions. No first-order dependence on arbitrary domain coefficient decomposition: the actual isomorphism of K_g above is canonical after chosen literal incoming columns. 
Likewise E motion from g=(i,j) toward h=(i,j') interacts only M_g same-column incoming labels p=(k,j), with rates μ_{p,j'}−μ_{g,j'} times [y_p] at target. K_g→all other possible target cell types zero outside its same-column D or same-row E support (CP0947 actual derivative). Thus Φ_D acts ONLY on direct sum all L_g and stays within each E column; Φ_E acts ONLY on all M_g and stays within each D row. Same physical owner may have both D/E moves; these are separate genuine factor directions, first derivative linear sum (mixed second-order terms irrelevant). This special source separation is particular to one W vector factor with occupied full W tangent; not claimed arbitrary higher cores or empty cells with surplus.

## 2. Sufficient actual two-sign criterion using active vs empty columns

Designate J the set of ACTIVE E columns (at least one actual owner), other E columns globally empty (C_j=0). Actual first derivative D output supported only in active columns; restrict every E move to an INACTIVE (globally empty) E destination coordinate, admissible actual rate restriction. Then its output supported only in inactive columns. These two target sets are disjoint, and source L/M coordinates disjoint as §1. Let
  D_supply_j=Σ_{i occupied at j}(R_i−1),
  D_need_j=Σ_{i empty at j}q_ij, for j∈J,
  E_supply_i=Σ_{j occupied in row i}(C_j−1),
  E_need_i=Σ_{j notin J}q_ij.
These are literal actual local source dimensions/coker dimensions, not raw unsupported ranks. 
If every D_supply_j≤D_need_j AND every E_supply_i≤E_need_i, then entire true K→Q derivative can be injective, yielding raw-independent ordinary tangent rank. 
If all reversed ≥, derivative can be surjective onto entire Q, yielding full ambient rank. 
For general mixed inequalities this proof gives at least sum_j min(D_supply_j,D_need_j)+sum_i min(E_supply_i,E_need_i) gain, not necessarily exact. Failure not a defect.

**Actual per-column D controllability**: Fix active column j. For one occupied source row i in that column, g is the ONLY owner in (i,j). Its other row owners p=(i,k),k≠j form distinct incoming label IDs. For ANY fixed empty target row i' in j, rate differences λ_{p,i'}−λ_{g,i'} may be chosen INDEPENDENTLY for all those p by setting λ_{g,i'}=0 and choosing literal other owner D components. Choices for different source rows i or target rows i' disjoint. This is only a local fixed-column coefficient witness, not globally asserting independent variables for every column. Thus each scalar incoming L coordinate can be routed to one chosen empty target c (set its difference to1 there, zero at other target destinations). Use any matching of min(total supply,total need) scalar source coordinates to target dimension slots across this column. All chosen p labels distinct across sources (only one source per row in this fixed column) and within; each p absent from its empty recipient central span (different D row and E col). In any target c the selected labels therefore project independently up to actual q_c by W-vector generic spanning, nonempty rank-open on SAME original core marks with true central ranks. Per-column local matrix under the chosen literal rates has the required rank. This proves a nonempty rank-open in ORIGINAL common W-mark and D-rate space (even though other columns may react to those same rates). Finite intersection of all active column rank-opens in irreducible space gives ONE actual D-rate array maximizing every such column's selected supply/demand rank. No cross different-column source cancellation: Φ_D block diagonal by E columns on L coordinates and active target Q.

**Actual per-row E controllability**: transposed argument, fixing D row i, sources its occupied cells, targets ONLY inactive columns. For each occupied g and each inactive target j', genuine μ_{p,j'}−μ_{g,j'} freely selectable for each same-column incoming p by setting μ_g=0 there; one g for that source col in fixed row. Every selected p absent target (distance2), distinct across source columns and within, rank of their projected vectors generic by actual W marks. Use complete bipartite matching up to supply/demand. Per-row rank-open lies in SAME original W and E actual rate space with all moves allowed only to inactive coords. Intersect all row opens and D opens and central ranks on one common irreducible physical mark/rate product. No requirement that separate convenient witness values coincide. Φ_E block diagonal by D rows on M coordinates, output ONLY inactive target set by allowed motion. 
Consequently actual Φ_D+Φ_E has rank at least sum of the attained ranks, because sources L vs M direct, target active vs inactive direct. For ≤ case all true K consumed; for ≥ all Q. CP0947 actual first derivative and CP0806 actual Schur at physical tangent coordinate specialization give required true generic ordinary tangent rank, using chosen finite actual rates then physical τ≠0. No secondary random projected orientations or generic arbitrary Hom premise. This is a genuine localization simplification, exact tied owner rate differences across columns/rows respected via rank-opens, not separately fixing global rate arrays per target. 

## 3. Explicit odd-minimum nonperfect family: lower floor actual independent

Choose an integer c≥3 odd (COLUMN POPULATION, not width). Set
    k=(c+1)/2,
    R=k c,
    P=R+c+1,
    d=cR+1,
    F=k d,
    H=R−c,
    e=F+H.
All vector dimensions positive; H>0 for c>=3. Choose ACTIVE J of F E-cols, others H empty. Construct uniform active roster with every row degree R and every active column degree c: count dR=Fc. Iterate active columns, give each c consecutive indices in cyclic list of d rows, advance c; c<=d, total positions integer multiple of d, hence each col no repeated row and each row exactly R distinct active cols. All remaining H cols empty. Actual ordinary count r=dR=Fc. True ambient N=P d e and tangent width S=P+d+e−2.

For active empty cells central q=P−R−c=1; inactive empty q=P−R=c+1. No empty surplus. Occupied source labels L count R−1,M count c−1. Thus for every active column:
    D_need = (d−c)*1 = c(R−1)+1 = D_supply+1.
Every D row:
    E_need = H(c+1) = (R−c)(c+1)
           = R(c−1) = E_supply
since 2R=c(c+1). Both actual ≤ gates satisfied. Therefore actual tangent span rank r S (raw independent) by §2. Total raw room EXACT:
    N−r S = dim Q−dim K
          = Σ_active(D_need−D_supply)+Σ_rows(E_need−E_supply)=F.
This also follows by expanding exact ordinary tangent counts and ambient. F>0, F<S since F≤e and P+d−2>0. Hence continuous critical value N/S=r+F/S strictly between r and r+1. These are actual true floor and true ceil, not selecting an arbitrary local partition.

## 4. Same dimensions, r+1 actual full upper by one extra owner

Choose any actual empty cell (i0,j0) in an ACTIVE col (exists d>c). Add one actual ordinary owner there. R_{i0}=R+1, C_{j0}=c+1, other degrees unchanged; active col list J unchanged, H inactive columns still empty. Still no empty surplus: in unchanged active rows/cols q=1, at any empty active cell whose row or col changed q=0, doubly changed cell is now occupied. In inactive columns q either c+1 or c. Therefore §1 true source decomposition applies again with updated counts and completely genuine actual r+1 independent parameters.

For each active col j≠j0, if row i0 was occupied in j, its D supply increased by1 (one more row-neighbor label) and target needs unchanged; if empty, supply unchanged, that target need decreases1. Hence D_supply=D_need now (old shortage exactly1). In j0 all remaining empty targets q=0 since col degree c+1, so D_supply≥D_need=0. 
For E capacity every existing occupied cell in changed col j0 gains one same-column incoming coefficient; new occupied cell adds actual C_new−1=c such coeffs in row i0. Thus E_supply_i nondecreasing (strict where affected), while inactive target dim H(P−R_i) unchanged other rows, decreases H at row i0. From old equality all reversed E ≥ gates hold. Therefore §2 actual physical derivative surjective, r+1 whole ambient rank N. This is independent exact upper, not inherited paper. Combining both critical ranks gives expected rank at every ordinary r' by taking subsets of actual r independent points or adding actual points to full r+1 witness. Different physical rank witnesses for the two r values may legitimately differ. No perfect-case approximation.

## 5. Unbounded odd-minimum, true dimension/aspect and scope

For c≡1 (mod4), c>=5, k odd, R odd, P=R+c+1 odd and grows quadratically. P<d because d−P=(c−1)R−c>0. d<e because e=k d+H,k>=3. Also e<(P−1)(d−1): e< (k+1)d since 0<H<d; P−1=R+c>=k+2 and d>k+2 give (P−1)(d−1)>=(k+2)(d−1)>(k+1)d. Thus sorted vector shape (P,d,e) strict balanced, not ordinary unbalanced tail, unbounded odd minimum. Aspect e/d≈k grows, differs from previous near-perfect odd-min families. 
Example c=5,k3,R15,P21,d76,F228,H10,e238, sorted (21,76,238), r=1140,S=333,N=379848, room228, true r+1=1141. Actual both-side transfer as proof, illustration only, no numerical rank computation. Construction works all odd c>=3 (min even for c≡3 mod4), c≡1 chosen for odd min. Could overlap earlier asymptotic/literature/PAPER all-rank scopes, not counted as necessarily new distinct formats; this is an actual standalone physical all-rank proof. Earlier perfect family separate; no general arbitrary odd minimum shape classification.

Sources: CP0947 genuine sparse selected-axis derivative Git49beea11313708a37d10108dd66d307c196af932 source fc1d2749d7e4f955c0173c5d447e523c6b9c4b9d394fad98e0da33698c116011; CP0806 actual Schur Git445979f3690c191449ba24a6268b476daaa1f377; CP0953 actual private-neighbor projection source4048fc09b149f32c8e6d85385a3892184edfbf248ea03774949ae236c8e89d84; CP0969 4b614bece01dd586a1c1047eb843eaaedafd7db189587c28eaf341178248a92a comparison (this new single-vector-kernel split bypasses secondary localization in its explicit support sector). Uses actual vector core identity and direct routing proved here; no external previously known PAPER upper. No H3/Lean, no official submission. Independent mathematics audit requested.

