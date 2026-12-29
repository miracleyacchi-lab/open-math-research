# One-owner width-two lower mixed states with bounded negative slack

Extend the independently accepted one-unit/width-two theorem to a precise larger negative slack needed by overlapping coordinate stars. Let W be a physical product, ambient M, C=w−1≥1. A has dimension2 and B dimension m≥2. Use one true own full point, P−1 external B-fibers, Q−1 external A-fibers, and assume
   Pm+2Q+C=2M m−k,   0≤k≤C+1 (integer),
   1≤P/2≤M−1, 1≤Q/m≤M−1,
   H_B=2(M−1)−P≥C, H_A=m(M−1)−Q≥C.
Then the actual mixed columns are independent, of expected rank 2M m−k. The transpose is identical. For k=0 this was the perfect width-two theorem; we prove all k≥1 here.

## 1. Actual star reduction and zero-owner strip peel

Choose coordinate owner W word e0. Its actual W tangent star has dimension M0=C+2, with C+1 neighbor coordinates. Use the same genuine pure chart onto its dense open with nonzero e0 coefficient. Fill each outside W word with two B-direction or m A-direction external fibers. The capacities u≤floor((H_A−C)/m), v≤floor((H_B−C)/2) permit u+v=M−M0: the same exact floor algebra as before gives the condition
   (C−k)/m ≤ C−ζ, ζ=parity(P+C).
It holds because C−k≤C−1, m≥2, C≥1; if the numerator is negative it is immediate. Both capacities are nonnegative. The adjusted active counts P',Q' keep slack −k and both H gates. In particular P'≥2+(C−k)/m≥2−1/m>1, so P'≥2. Also Q'≥m+[C(m−1)−k]/2≥m−1/2, so integer Q'≥m. Thus actual adjusted density gates hold. It suffices to prove the active single-vector core state M0=C+2, with arbitrary active external W labels, and lift by the dense true chart as before.

Write P for adjusted P, put
   d=C+1, r=M0−P∈[0,C], t=P−2=C−r≥0,
   D=M0+r=d+r+1, x=P−1=d−r.
H_B gives P≤M0; H_A is (t m+C+k)/2≥C, or t m≥C−k. Use exact zero-owner B peels of width q=2/gcd(P,2) whenever the remaining m1=m−q≥2 obeys t m1≥C−k. This preserves the expected slack, rather than requiring a perfect residual; the removed directional-only block is perfect as before. The residual Q1 is integral and at least m1: for m1=2,
   Q1≥[2M0−C−k]/2≥3/2,
and for m1≥3,
   Q1−m1≥[C(m1−1)−k]/2≥(C−1)/2≥0.
Upper density follows from H. Thus all actual common-open directional peel implications hold, and an independent residual gives independence of the original (the full tangent column dimensions decompose by those physical blocks). We deliberately stop at width at least2, avoiding any unjustified lower density at width1.

At terminal m, if t>0, minimality implies
   m<max(2,(C−k)/t)+q.
If t=0, the H gate implies k≥C=r and q=1, so terminal m=2. Let b=m−1 and A_ext=Q−1. The exact arithmetic is
   2A_ext=b D + r−k.
We now prove the terminal rank explicitly.

## 2. The active slot construction, local deficient or full

Let owner be e0⊗a0⊗b0, with A basis a0,a1 and B basis b0 plus b complementary slots b_j. Its tangent kills all W at (a0,b0) and e0 at the neighboring A/B cells. Write V=U⊕R with dim U=x, dim R=r, and choose distinct eigenvalues on a basis of U defining diagonal Λ. Use the x external B labels u⊗(a1+λ_u a0), one per U basis. Their b0 columns fill the first U; their other columns identify last U with minus second ΛU in each slot. They are independent. The residual row space has first R shared across slots, and in each slot second V and last (C e0⊕R), local dimension D=d+r+1.

Two precise slot procedures are available.
(a) For any integer a_j≥0 with 2a_j≤D, choose a_j external A labels all with B vector b_j, independent in this slot and with no first-strip contribution. If a_j≤r, simply choose that many R basis vectors. Otherwise choose all r R labels, one e0+u0, and a_j−r−1 disjoint U-pair sums from other U directions. There are enough U directions since 1+2(a_j−r−1)≤x follows from 2a_j≤D. Their a0 columns are independent second directions, and a1 columns are independent last R/e0 and Λ pair differences modulo their a0 span. Thus all 2a_j columns independent.
(b) For a_j with 2a_j=D+e_j, 0≤e_j≤t and integral, choose e_j designated distinct first R directions (e_j≤r in the applications below). Use the perfect slot construction: all r R labels, e_j duplicated R labels plus single U coords with B vector b_j+b0, one e0+u0, and s_j=d−a_j pair sums. The exact identity x=1+e_j+2s_j gives all required U basis coords, s_j≥0 by e_j≤t. Their a0 and a1 columns fill all D local rows and additionally those e_j first R directions, all independent. Across slots allocate designated first directions disjointly.

Both constructions are genuine single-vector active W labels and true A,B directions. They use the same Λ for all slots (distinct eigenvalues), so no inconsistent selection of per-slot graph data.

## 3. Terminal allocation when r≥k

Put R_def=r−k≥0. Want total e_j=R_def in procedure (b), each 0≤e≤t and parity D. Total capacity b t≥R_def follows from tm≥C−k. If D even, parity of 2A_ext implies R_def even, so choose in steps2. If D odd and b≤R_def, parity matches b and we can choose each at least1, then steps2 up to t. These allocations fill all local rows and exactly R_def distinct first directions, leaving k unused first directions and no column dependence.

It remains if D odd and b>R_def. For t>0, (C−k)/(C−r)≤r+1−k=R_def+1 because (r−k)(C−r−1)≥0. Thus minimality gives m<max(2,R_def+1)+2. If R_def≥1, parity b≡R_def mod2 implies b≤R_def, contradiction. If R_def=0, parity forces b=2 (m=3); here r=k≥1. Choose one slot with a_j=(D−1)/2 via procedure (a), and the other with a_j=(D+1)/2 via procedure (b) using one first R direction. The latter e_j=1 is allowed because D odd ⇒t odd≥1. The total A count is D, exactly as required. All columns are independent: only the allocated first direction is used across the two slots, which otherwise occupy disjoint local rows. The total unfilled dimensions are r−1 first plus one local, exactly r=k. The t=0 case has P=2 even, hence D even and was already covered.

## 4. Terminal allocation when r<k

Here C−k<C−r=t if t>0, so minimal m≥2 means m≤3 (q≤2). If t=0 the same holds (indeed m=2). Thus b≤2. We want allocate A_ext among these b slots with each a_j≤floor(D/2), using only procedure (a). If D even this is immediate from 2A_ext=b D+(r−k)<bD. If D odd and b=1, parity forces k−r odd positive≥1 so 2A_ext≤D−1. If D odd and b=2, parity forces k−r even positive≥2 so 2A_ext≤2D−2. In both cases the desired allocation exists. All external A columns are independent slot by slot, no first residual is used. The total expected codim is k by the exact count, as required. No missing first directions are treated as a rank failure, because this is a lower state.

## 5. Return to actual pure core

The active witnesses give the nonzero expected-rank minor with owner e0 fixed and arbitrary external W vectors. Through the genuine zero-owner peeling common opens the same is true in the original active dimensions. Intersect this open with the dense affine star chart for each external W vector and lift each by actual pure physical labels. The outside full coordinate blocks were genuine true fibers; their quotient has precisely these active projections. Hence the original physical mixed rank is exactly its expected lower rank.

This theorem is restricted to the indicated k≤C+1 and width two, one owner, with literal H/density gates. It does not assert arbitrary negative slack, multiple owners, a pure global critical rank, or Lean validation/priority.
