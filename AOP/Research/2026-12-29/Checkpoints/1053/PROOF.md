# Exact fixed-dimensional nonperfect paired binary-block sign allocation via parity/active-branch lattice hulls

2027-01-01 JST. General arithmetic consumer of true COMPLETE binary marked exact rank CP0883 (paired-strip gate only), actual supported physical splitting, and independently accepted 2D lattice polygon normality source2aeee192..., previous PERFECT affine-plane binary-block gate source1eea14bf... retained (more compact for perfect). This extends to arbitrary lower/upper same-sign marked budgets at arbitrary positive dimensions/counts without a false 3D normality assumption. No global AOP or arbitrary marked exact verdict; only exact existence within indicated supported paired block class and optional conservative unit block. No tensor rank calculation, Lean/H3.

## 1. Actual even-width binary blocks and sign conditions

Actual three vector dims (a,b,c), a,b>=2, arbitrary t ordinary and u A,v B,w C aux. Put n=t+w, P=ab, G=a+b−2, H=P−n. If H<=0 actual common C radial marks alone full; otherwise H>0. Suppose c=2m. Split physical C into m actual binary subspaces. Let own ordinary s, A aux x,B aux y in one block; outside true ordinary + existing C aux gives n−s C-direction full fibers. Require paired-strip independent-owner domain 2<=s+x<=b,2<=s+y<=a, s,x,y>=0. Actual binary exact source thus true local rank min(2P,2n+sG+a x+b y). Lower supported raw-independent requires sG+a x+b y<=2H; upper supported full requires opposite. Total raw across blocks exactly original t(c+G)+a u+b v +c w=c n+tG+a u+bv. If ALL corresponding signs succeed, actual parent raw independent/full by true direct sum and common labelled parameter open intersections (own labels and genuine outside radial inputs freely variable per block, shared physical labels not copied; finite nonempty opens meet). Conversely in this particular paired supported-block pattern, raw/full implies these local signs. No outside count or arbitrary generic exact claim.

Key integer transformation, not generic vector-space simplification:
    X=s+x, Y=s+y
    2<=X<=b, 2<=Y<=a; 0<=s<=min(X,Y).
Then sG+a x+b y = a X+b Y−2s since G=a+b−2. For lower sign exact allowed integer s interval
    L=max(0,ceil((aX+bY−2H)/2)), U=min(X,Y).
For upper sign exact interval
    L=0, U=min(X,Y,floor((aX+bY−2H)/2)).
Require L<=U. Aggregate identities
    Σ X=t+u, Σ Y=t+v, Σ s=t.
Thus each s<=t<=n automatically at real allocation; no separate per-block t cap needed. x=X−s and y=Y−s nonnegative actual integers. We solve these EXACT integer intervals without falsely assuming lattice polytopes in three variables have integer decomposition property.

## 2. Split into constant many two-dimensional lattice categories

Write X=p+2ξ, Y=q+2η, p,q∈{0,1}, ξ,η integers. Define ε=(a p+b q) mod 2 (0 or1), equal parity of aX+bY−2H. Then the relevant ceil/floor terms are integral affine in (ξ,η):
    Z_+=(aX+bY−2H+ε)/2,
    Z_-=(aX+bY−2H−ε)/2.
Numerator constant correct parity, all coefficients integer after substitution.

Lower: choose p,q, choose LI∈{0,Z_+} as a specified maximizing branch (enforce LI>=0 and >=Z_+), choose UI∈{X,Y} as minimizing branch (enforce UI<=X,UI<=Y), and LI<=UI. With box 2<=X<=b,2<=Y<=a, all conditions are linear affine inequalities on (ξ,η). There are at most 4*2*2=16 categories, each bounded convex real polygon, possibly empty or degenerate; both eligible branches on ties harmless. L=LI,U=UI integral affine exactly on this category.

Upper: choose p,q, L=0, choose UI one of X,Y,Z_- (require UI<=all three, UI>=0). Same box. At most 4*3=12 categories. Again U=UI integral affine exactly. These categories union equals all feasible X,Y with true s interval, no approximation. Distinct category choices for ties simply alternative valid assignments.

For each category α let Q_α be the integer hull of its allowed integer (ξ,η) (not the real polygon). Generate exact hull by iterating integers ξ in its box range, for fixed ξ all affine inequalities in η give integer lower/upper endpoints by signed floor/ceil; discard empty slices. Include actual endpoint points for each ξ, convex hull gives exactly all feasible integer pairs (every internal point on endpoint segment, converse generators valid). Can choose to iterate smaller original X/Y coordinate by literal interchange, hence O(min(a,b)) candidate-slice count per category. No tensor ranks, no enumeration of owner triples. Constant many categories; integer hull can be dimension0/1 as normal.

## 3. Exact fixed-dimensional integer feasibility, not 3D IDP

For every category α choose nonnegative integer k_α = number of binary blocks assigned to it, aggregate integer pair (A_α,B_α)=sum of their ξ,η, and aggregate integer ordinary count S_α. Necessary and sufficient within category:
  (A_α,B_α)∈k_α Q_α,
  Σ lower capacities <= S_α <= Σ upper capacities,
where lower/upper sums computed directly from affine L_α,U_α: if L(ξ,η)=l_1 ξ+l_2 η+l_0 then sum=l_1 A_α+l_2 B_α+l_0 k_α, similarly U. If k_α=0 require all aggregates zero. If Q empty force k zero. For actual finite nonempty hull, membership in kQ exact linear scaled edge inequalities, segment/point case similarly. For each positive k, integer pair in kQ decomposes into k allowed actual integer pairs by independently accepted dimension-2 lattice normality (at most three distinct pair types from unimodular triangle). Because Q contained in original real category polygon, all integer points of Q are allowed. No normals of 3D count polytope invoked. For the decomposed actual pairs, their individual integer intervals in s have endpoints exactly L,U. Aggregate sum of integer intervals is EVERY integer between endpoint sums (choose increments from lower sequentially), hence S_α attainable. This last step does not assert independent new label variables: allocations are just genuine nonnegative integer counts.

Impose global linear equalities
    Σ k_α=m,
    Σ (2 A_α+p_α k_α)=t+u,
    Σ (2 B_α+q_α k_α)=t+v,
    Σ S_α=t.
Then recovered per-block s,x=X−s,y=Y−s are exact counts, all in actual paired-strip domain and corresponding sign. This is at most 16*4=64 integer variables lower, 12*4=48 upper, fixed number independent of gigantic marked population, all linear integer feasibility. Necessity directly from assigning each actual block to one valid active-branch category, aggregating pair/s. Sufficiency via category-local 2D IDP plus integer interval allocation and proved true binary-block split geometry. At most3 distinct pair types per category before distributing ordinary s; distribution can use aggregate intervals without exhaustive global search. No general runtime bound on exact integer LP or explicit full witness reconstruction claimed. This is exact feasible support-class predicate for BOTH nonperfect signs, arbitrary actual weights and counts. Complementary previous perfect plane-hull method can remain much smaller for raw perfect. It is incorrect to use that perfect-only affine plane normality on NONperfect region; this parity/branch construction is separate and valid.

## 4. Odd c optional width-one restricted slot

If c=2m+1, choose one physical width1 slot and binary others. For this unit slot optional conservative pattern uses **matrix local raw independence** before external n−s radials: either (s,x,y)=(0,x,0) with 0<=x<=b; or (0,0,y) 0<=y<=a; or singleton ordinary (1,0,0). This follows exact matrix core rank and raw overlap loss s(s−1)+s(x+y)+xy when raw counts not truncated. These patterns always satisfy true local raw independence, and after n−s external radials actual rank min(P,n+sG+a x+b y). Apply same chosen sign to sG+a x+b y versus H. For pure categories variable x or y in exact interval (floor/ceil H/a or H/b), singleton sign G versus H. Choose one of at most three types, subtract its literal counts from totals t,u,v (nonnegative remaining); shared n stays ORIGINAL t+w because outside ordinary in binary child includes this unit ordinary if present. Use affine global sums above with remaining totals. n−s always nonnegative at any real allocation by total ordinary. In lower raw-independent proof, these are all possible unit-slot raw-independent patterns (truncations cannot give raw independence under load<=P, and overlap formula excludes others). In upper this deliberately restricts unit to those raw-independent local patterns; actual saturated mixed matrix unit may be full by other true exact conditions, not claimed here. Thus odd c exact within specified paired+conservative unit class, no arbitrary upper unit completeness. c=1 unit alone handled by same type test; actual general matrix exact may do more.

## 5. Consequence

Each passing lower/upper sign is unconditional actual marked affine rank raw/full respectively by CP0883 actual complete paired blocks and true unit matrix case, not arithmetic-only. In particular true perfect and t>0 with all aux divisible t lifts by general inverse theorem to actual ordinary perfect root (all ranks). Nonperfect actual ordinary critical lower/upper require separate true proofs and can consume this gate on their genuine recursively split marked children. No failure means actual defect; singleton-strip or other binary cases and different splits may solve further. This extends earlier central-free-slot hull sign allocation to true ordinary-rich mixed binary blocks with arbitrary counts. No prior proof replay/no new tensor computation.

