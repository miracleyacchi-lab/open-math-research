# Min3 swapped singleton/triple: actual reserve directions and full literal Cauchy rank outside the integer reserve gap

30 December 2026 JST. This supplies actual joint moment+literal maximum rank for a new explicit floor AND ceiling subset in compact sorted aspect (8/7,5/4), using the preceding actual three-pole moment theorem. It is not a full min3 classification: an explicit rounding gap remains. New features are the exact primary literal Cauchy formula, a generic literal reserve rank lemma, and a concrete actual constrained-Gale witness with genuine projected triple maps annihilating that reserve. No numerical scans or H3 Lean work.

## 1. Scope and exact rank gate

Use the swapped singleton/triple chart of AOP-2-A3-SwappedSingleton-PairedRawThreePoles-ActualTallCanonicalRelay-MomentRank.md and its explicit finite-gate/generic-module clarification. Larger width named b:
    p=r-b=h, u=2b-r=m+h, q=r-c, v=2c-r, w=q-v,
    r=m+3h=v+2q, 3v<2q<4v, 0<m<h, m>=h-m.
The actual combined conormal room is
    D_exp=mv-hw-r=abc-r(a+b+c-2) with a=3.
Choose an integer d>=1 satisfying
    m>=d, v>=4d, w>=3d, v-w>=d, H=2(v-w)<=v-d,
    w<v-d, w>=(v-d)-w.
The complement moment pair has tall left dimensions m,h and wide right dimensions v-d,w, so require the same exact adjacent-or-ordered canonical-chain gate as the preceding raw theorem for these sizes. On fixed compact subintervals of aspect (8/7,5/4), for bounded d these size and chain gates hold at both critical ranks eventually.

If either
    ROW sign:    md >= r  and  m(v-d) >= hw,
or
    COLUMN sign: md <= r  and  m(v-d) <= hw,
then the actual joint conormal dimension is max(0,D_exp), hence the true tensor tangent rank is min(3bc,r(b+c+1)). The d=0 case with mv<=hw is already covered by the preceding raw injective theorem. No conclusion when no such integer reserve d exists.

In particular for large compact-aspect critical floors, if D_exp>=m the row interval
    ceil(r/m) <= d <= floor((mv-hw)/m)
contains an integer and this proves their exact floor. For ceilings whose overshoot -D_exp>=m, either the previous raw injection covers them or the column interval
    ceil((mv-hw)/m) <= d <= floor(r/m)
contains an integer, proving exact upper. With smaller expected room/overshoot, those same intervals sometimes still contain an integer. This is a useful exact signed arithmetic gate, NOT an assertion of all near-perfect cases. The remaining rounding gap is real for this argument: if no integer d fits, a heterogeneous reserve or actual residual allocation is required. No universal literal rank claimed.

## 2. Exact primary literal Cauchy formula at singleton→triple pairs

For one target long triple let its pivot nodes be x,y and free node f; source singleton node s. Primary pole z0 is distinct. Set P(t)=(t-x)(t-y), R=P(s)/P(f). Use the actual free-X derivative coefficient xi and primary-pole normalization of the previous chart. The target U basis triple has coordinates
    U_x=-(y-f)/(y-x), U_y=-(f-x)/(y-x), U_f=1.
The genuine cross source-U derivative is
    U'_x=-xi (y-s)/(y-x), U'_y=-xi(s-x)/(y-x), U'_f=0.
The primary normalized moment image contribution is lambda_0=xi R (f-z0)/(s-z0). Eliminating its actual long baseline image B0 V gives the literal response at physical target l as
    (U'_l-lambda_0 U_l)·(V v_s)_l.
This follows from the same quotient pivot elimination as the earlier exact combined formula; no independent diagonal variables are created.

Normalize the shared actual pair scalar as in the three-pole raw W calculation of the preceding source:
    Gamma = xi R (f-s)/(s-z0) ·(x-z0)(y-z0)(f-z0).
All factors nonzero in this chart, so Gamma arbitrary independently per source-target pair. The extra-Q moment response then has L_j(h,s)=a_hj Gamma_hs b_sj as previously. Direct substitution in the literal response gives the exact primary formula
    U'_l-lambda_0 U_l = Gamma c_l/(s-l),
where
    c_x=(f-y)/[(y-x)(y-z0)(f-z0)],
    c_y=-(f-x)/[(y-x)(x-z0)(f-z0)],
    c_f=1/[(x-z0)(y-z0)].
For example, in the x formula cancel (s-y) against P(s), factor (f-y)/[(y-x)(f-s)(x-z0)(y-z0)], and the remaining bracket is
    (s-z0)(f-x)/[(s-x)(f-z0)]-1
    =(x-z0)(f-s)/[(s-x)(f-z0)],
giving the displayed x factor; y is the same direct subtraction. The free row is just -lambda_0 with the stated normalization. Thus every c_l nonzero and the literal response is genuinely Cauchy, tied to the SAME Gamma entries as the raw moment. There is no per-target-row arbitrary beta claim.

At nonzero small extra-Q weight eta the long baseline moment image remains injective; its literal normalization tends to these primary formulas as eta→0. The normalized moment quotient derivative divided by eta is the Wmap of the previous raw theorem. In the limiting joint matrix one keeps literal rows unscaled, and W rows divided by eta. Singleton literal source rows are just (V v_s)_s. It is harmless and precise to initially use the whole V^m domain and stack these m source rows along with the h long triple's 3h literal rows and hw moment rows. Eliminating the nonzero singleton source literal pivots is exactly restriction to the true combined source hyperplanes. Therefore the full extended matrix's maximum rank min(mv,hw+r) is equivalent to the required true combined derivative maximum rank, given the proved baseline long injective pivots. All literal rows are the actual original ones.

## 3. A common reserve K and exact generic literal rank on it

Choose a fixed d-dimensional coordinate subspace K⊂V and write V=K⊕R, dim R=v-d. We will realize all three projected right maps M_j with M_j|K=0, arbitrary generic on R. Therefore the limiting moment block kills every K variable, reserving the full K^m domain for literal constraints.

We first prove a generic rank lemma for the ACTUAL literal coefficient form in §2. Write ell_l=(V_row at physical label l)|K, a covector on K. The reserve literal matrix is
    source s row: ell_s(v_s);
    target triple h,l row: sum_s Gamma_hs c_hl/(t_s-t_l) ell_l(v_s).
All these scalar Cauchy coefficients are nonzero for the distinct generic physical nodes. For generic actual covectors ell_l and generic Gamma (one shared scalar per target/source pair), this matrix has rank min(md,r), r=m+3h.

Proof by a convenient rank witness, not an assumption of independently chosen literal target arrays. Choose a basis e_a of K, a=1,...,d. Assign each singleton source row ell_s to pin one coordinate e_a^*, balancing their counts S_a as floor(m/d) or ceil. This realizes m independent source pivots (each in its own source group) and leaves m-S_a source coordinates of type a. Since m>=d, every coordinate is used and these chosen actual restricted row vectors can have full column rank d.

For row-full literal rank md>=r, choose integer target coordinate counts T_a<=m-S_a with sum 3h, possible since total capacity m(d-1)>=3h. Each T_a<=m<h. Assign the THREE labels of each target triple distinct coordinates with these counts. Existence follows from integral bipartite matching between h target groups each demand3 and d coordinates capacities T_a, with unit edge capacities: every coordinate demand <=h, total 3h and d>=3 (indeed d>=ceil(r/m)>4). Equivalently use the cut inequalities min(k,3)h for any k coordinate nodes; if k<3, sum T≤kh, otherwise≤3h. Thus such assignment exists.

For column-full literal rank md<=r, choose T_a=m-S_a, so sum m(d-1)<=3h, each T_a<h. Assign at most three distinct coordinates to each target group with these exact counts, using the same flow cut inequalities (if d<3, capacity per group min(3,d), total m(d-1)≤h min(3,d)). Unused target literal rows can be arbitrary; they will not be needed in this rank minor. In both cases specialize each used target covector to the assigned coordinate e_a^*.

After source pin elimination the target matrix decomposes into independent coordinate submatrices. In coordinate a, used targets are in DISTINCT groups h, one per group, and source columns are the unpinned sources for that a. Entries are the freely variable shared Gamma_hs times a fixed nonzero literal Cauchy scalar, with distinct (h,s) positions. Thus it has generic rank min(T_a,m-S_a): any desired square subminor with distinct rows/cols has a nonzero determinant monomial along its matching (different bijections use different Gamma entries). For each coordinate this is a nonempty rank open on the SAME Gamma space; intersect the finite opens, so all the coordinate ranks hold simultaneously. Combined with source pins this proves min(md,r). Returning from these specialized covectors to generic actual V_row restrictions is ordinary rank-open: the witness is in their full affine coordinate parameter space (and V_K full column rank, remaining V columns can be freely extended). For fixed distinct generic nodes all coefficient scalars were actual and nonzero. Therefore the literal reserve rank is a nonempty open in physical (t,V,Gamma) variables, not a claim that arbitrary ell rows can be realized after arbitrarily fixing the moment maps. The actual joint incidence in the next sections ensures the two needed opens meet.

## 4. Actual constrained right triple dominance with all maps zero on K

Use the same polynomial-matrix construction as in the preceding three-pole raw proof: H=2(v-w) short columns degree4, L=2q-3v=v-H long columns degree5, r=4H+5L; determinant simple gives physical t_i and left null V_i, exact polynomial interpolation kernel P_short,t P_short,P_long. The projected extra-pole relation subspace in V^3 is S=span(X,D_p X,Z), dim2H+L=3v-2w, with actual invertible slot matrices. The raw row map from y annihilating [V,DV,B0raw] gives precisely S^perp in V^{*3}, as proved there.

Let M_j|R:R→W be arbitrary generic onto maps, extend by zero on K. Choose H short stacked columns X in ker(M|R^3)∩ker(M D_p|R^3). Its slot projections are onto R by the same linked-short common-output argument: three outputs c'_j y with y∈W arbitrary, plus independent kernels. Since H<=v-d, choose H generic short columns with full independent component rank in R at all slots. Then X,D_p X jointly independent. Choose L generic long stacked columns Z in ker M over V^3. Their slot projections onto V, and their projections to R^3 cover ker(M|R^3) of dimension3(v-d)-w. Hence they complete all slot matrices [X_j Z_j] to invertible v×v simultaneously, AND are independent modulo projected short+shift span because
    2H+L=3v-2w <= 3(v-d)-w
exactly w>=3d. Thus S projects injectively into R^3 (S∩K^3=0) and is annihilated by the desired actual M. This proves dominant compatible incidence onto arbitrary generic triples on R. The evaluation-array incidence with full slot ranks and injective projected S is a nonempty open, and choosing W onto row functionals annihilating its projected S in R^3 is a full-row open vector bundle over it, so irreducible. The joint determinant/root-projective-slot dominance of the previous raw proof applies unchanged to degree4/5 columns. Slot scaling preserves K^3 and projected incidence, and reweighting the actual three extra Q poles absorbs inverse slot scale changes of M. Thus generic physical nodes jointly with arbitrary projected M_R triples up to harmless slot scales are available from actual P. The right maps kill K exactly, not approximately.

At the level of actual V,t, denote the six raw blocks [V,DV,R0 V,R1 V,R2 V,R3 V], Rj=(D-ζ_j)^(-1). Work on the nonempty open where V,DV full 2v, first3 raw blocks full 3v, whole six blocks span r, and the last three K-restricted raw blocks are independent modulo the first three blocks (rank3d). The latter is exactly the S∩K^3=0 condition. The top v rows of Y^T annihilate V,DV and have prescribed identity values on R0 V; its bottom w rows annihilate V,DV,R0 V and also Rj V_K for j=1,2,3. Thus this normalized row incidence is an affine vector bundle over that irreducible physical base: top row fibers are affine of dimension r-3v=2w, bottom fibers of dimension2w-3d, constant by these ranks. The arbitrary projected M_R incidence and actual polynomial module just proved give the desired dominant right maps on this normalized space (choose bottom rows from the actual annihilator of the raw relation projection, top rows any normalized B0 preimages). Exact full [Y,DY] rank is an additional open in this space. The following explicit construction proves it is genuinely nonempty with the reserve constraint; it is NOT implied solely by generic rank of the unreserved Gale chart.

## 5. Explicit actual constrained Gale rank witness

For each scalar V basis column use disjoint blocks of physical nodes, putting that column equal to 1 on its block and zero outside. For a block of length L0 with nodes t_i distinct away from all poles, write P_block(t)=prod_i(t-t_i), and a row supported there by
    y(p)_i=p(t_i)/P_block'(t_i).
If deg p<=L0-3, this annihilates both that V and D V (barycentric leading-coefficient identity). Its extra or primary evaluation on Rj V is
    -p(ζ_j)/P_block(ζ_j).
Indeed the Lagrange partial fraction identity at ζ gives this with sign because Rj entry=1/(t_i-ζ_j). Multiplication by D changes y(p) to y(tp). The full V^perp within its block is represented by polynomials of degree<=L0-2, of dimension L0-1 (same leading coefficient identity). These are coordinatewise exact algebraic statements.

For EACH reserve V column use the following gadget of four V columns on disjoint node blocks: its reserve block of length6, plus three OTHER nonreserve blocks of length4. Total 18 nodes, v contribution4,q contribution7,w contribution3. Top Y row for the reserve column is y(1) on its block. No bottom row directly on reserve. For each of the three nonreserve columns indexed j=0,1,2 give its top row local y(1) in its length4 block AND an extra reserve-block component
    y((t-ζ0)t^j)
in the length6 block. Give its bottom row local y(t-ζ0) in its length4 block, no reserve component. All these rows annihilate V,DV because their degrees are <=L0-3. Top R0 values are nonzero diagonal scalars only (the extra reserve components vanish at ζ0), bottom R0 values zero. Rescale top rows to identity; span arguments do not depend on this normalization. The bottom rows have zero on all reserve positions, so each kills Rj V_K exactly for every j.

To check [Y,DY] full complement rank in this gadget, each nonreserve length4 local quotient has dimension3, and the displayed top and bottom with their D rows span local polynomial degrees0,1,2. Their local redundancy D top-ζ0 top-bottom is actually zero on that nonreserve block, but gives in the shared reserve block exactly y((t-ζ0)^2 t^j) from the extra top component. The three j=0,1,2 such vectors, with the reserve top y(1) and its D y(t), span all reserve V^perp of degree<=4 (independent by leading degrees 0,1,2,3,4). Thus the full pair-stack spans 3+3+3+5=14 dimensions, the full gadget complement 18-4=14=2q. There are 7 rows as required. This argument is a source-level exact rank proof, no independence of external row arrays.

Use d disjoint copies of this gadget (one for each reserve basis column). Remaining v-4d nonreserve columns use scalar blocks of length5 for exactly w-3d columns and length3 for exactly v-w-d columns. Both counts nonnegative by the finite gate. In length5, take top y(1), bottom y(t(t-ζ0)); their D pairs span degrees0,1,2,3, full complement4; bottom primary eval zero. In length3 take only top y(1), D pair full complement2. All bottom rows supported entirely away from reserve columns, so the desired additional Rj V_K constraints hold exactly. Total nodes
    18d+5(w-3d)+3(v-w-d)=3v+2w=r,
top rows v, bottom rows w, total q=v+w. Full [Y,DY] holds by direct sum of the exact gadgets.

All raw rank conditions of §4 hold in this SAME witness. The scalar rational functions 1,t,R0,...,R3 span all degree<=5 polynomials after multiplying common denominator D_all, hence evaluate with rank min(6,L0) on each block (nonzero diagonal scaling). Every L0 is 3,4,5,6, so the full six raw blocks have full r rank. The first three raw functions after primary denominator multiply span Poly2, rank3 on every L0>=3, so first3 raw rank3v. On each reserve length6 the six raw functions are fully independent; thus its three extra raw columns are independent modulo its first three, and across other reserve blocks by disjoint supports. This is exactly extra K rank3d; no relation of S supported purely in K^3. Thus the explicit constrained rank witness lies INSIDE the constant-rank physical base of §4, not merely in a degeneracy at its boundary. Its V rows are actual nonzero rows, its normalized Y exact. All additional generic conditions are open on that irreducible base, so can be intersected afterward.

## 6. Joint actual moment and literal rank opens, and final consequence

The normalized constrained actual (nodes,V,Y,Gamma,κ) parameter space is irreducible by §4: actual V rows and scalar nodes are free on its nonempty rank base, and the Y normalization/reserve constraints have constant affine fiber rank. Exact [Y,DY] is a nonempty open by §5. Generic literal rank on K is a nonempty open on the same base extended by Gamma, by §3. It does not require all actual moment parameters to have been fixed before literal selection; rather, we will intersect the two nonempty opens in one actual constrained space.

For M_j on R, use the previous exact physical left pole-degeneration proof and the clean abstract mechanical relay with right dimensions v-d,w. It proves a nonempty rank open attaining min(m(v-d),hw) for the actual W matrix restricted to R^m, with K^m identically zero in this limiting moment component. By the dominant actual polynomial interpolation/slot-constrained right map construction of §4, this rank open is nonempty on the SAME normalized constrained (nodes,V,Y,Gamma,κ) space. Its node and slot-scaling requirements meet the genuine interpolation relation incidence; pole weight κ absorbs slot scalars as before. The other generic module-chart coverage clarification of the raw theorem applies with these same polynomial degrees. In particular no independent raw pole columns are inferred from degree counts. Thus the exact Gale rank, literal reserve rank, and complement moment rank nonempty opens intersect by irreducibility. All use one actual V, one actual Y, one shared Gamma and the actual same nodes.

At the combined limit (extra-Q eta→0 with W rows normalized by eta, literal rows unscaled), reorder domain into K^m and R^m. Its stacked extended system consists of hw W rows, with zero on K^m and maximal rank on R^m; and r literal rows including each singleton coordinate and each triple target literal, with full min(md,r) rank on K^m. Their values on R^m may be anything and are not assumed independently random. In the ROW case use the literal full-row K block and the moment full-row R block to get the whole stacked row-full by ordinary triangular elimination. In the COLUMN case use W injective on R to force those vectors zero, and literal injective on K to force the remainder zero, giving full column rank. These are exact block rank arguments with the actual coupled literal rows. The nonzero combined minor persists at small finite extra-Q eta, then the genuine X perturbation and the exact original conic Gale criterion yield actual tangent minimum dimension, as claimed.

The chosen reserve K only kills the limiting normalized projected W maps, which is enough since the combined nonzero minor is a leading actual limit; we do not assert that arbitrary finite-eta source K rows kill every moving moment component exactly. This is ordinary characteristic-zero two-scale rank transfer.

## 7. Residual scope

At both literal critical integers in a fixed compact sorted ratio interval (8/7,5/4), the finite size and chain gates hold for bounded d eventually, as in the preceding raw theorem (replace v by v-d, a bounded change). The row/column interval in §1 is the remaining exact reserve arithmetic; d is bounded on any such interval because r/m and |D_exp|/m are bounded. If that interval contains an integer, the proof is actual and unconditional for that shape. If not, a mixed reserve of size d on some source components and d+1 on others or a genuine extra residual transfer is still needed. Near-perfect floor/ceiling cases cannot be declared full expected rank by the raw moment theorem or by this reserve proof without the integer interval.

Outside the swapped interval q/v∈(3/2,2), and at finite small widths where the explicit gates fail, no new classification is asserted here. This work is a proof of a substantial min3 subfamily, not a completion of all AOP or a numerical scan.
