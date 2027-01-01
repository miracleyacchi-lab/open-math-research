# Exact arbitrary two-weight central slot allocation via two-dimensional lattice polygon normality

2027-01-01 JST. Mathematical arithmetic extension of three-aux t0 actual supported-slot source59d0f4bbcb888509230740c2811842e6e3dc2266222709a1e7ca979489c562dd and independently audited arbitrary-order complete two-aux sourcea03f2bfc20e7e84d983574038c3cd7af2d07205927222fcc285a264888fda357. Removes the divisibility assumption from the exact CENTRAL-only lower/upper coordinate-slot certificate. This is necessary and sufficient for a specified arithmetic/support pattern, not for actual arbitrary tensor rank. No tensor search or numerical rank calculations.

## 1. Actual input and exact admissible slot sets

Actual A,B,C widths a,b>=2,c>=1, all remaining literal axes W of product D>=2, no ordinary, only A,B,C-direction aux counts u,v,w. Core P=abD, H=P−w. If H<=0 common actual w radial labels already fill all core in each C coordinate slot, hence original full rank; assume H>0. Define central caps X=b(D−1),Y=a(D−1).

For per-slot true counts x,y within 0<=x<=X and 0<=y<=Y, complete actual two-aux core rank theorem gives local affine corank (P−a x−b y)_+. With shared w true pure scalar labels, actual supported slot corank (H−a x−b y)_+. Common physical label open intersection ensures exact direct sum across c true primary C coordinate slots, as proved earlier. Thus:
 lower raw independence for supported pattern if each load a x+b y<=H;
 upper full rank for supported pattern if each load a x+b y>=H.
Conversely, among CENTRAL-only supported slots, actual raw independence implies each local load<=H and full rank each load>=H. Therefore for a prescribed sign the exact existence task is to realize (u,v) as sum of c integral pairs of the corresponding set
  T_lo = { (x,y)∈Z²: 0<=x<=X,0<=y<=Y,a x+b y<=H },
  T_hi = { (x,y)∈Z²: 0<=x<=X,0<=y<=Y,a x+b y>=H }.
These sets are finite lattice points of convex bounded real polygons; may be empty or degenerate. Other aux types or local heavy/pure exceptions not included in this central class (perfect exception theorem remains separate). If upper counts exceed central capacity, one may prove upper using a feasible subset and append true labels, but exact fixed-count pattern below does not require such step.

## 2. Precise integer hull criterion (all widths, no a|b)

Let T be the chosen sign set, Q=conv(T), with empty Q if T empty. Then
    EXISTS c true slot pairs in T summing to (u,v)  ⇔  (u,v)∈c Q.
Here (u,v) is integer, c positive integer. Necessity by averaging obvious. Sufficiency is the elementary two-dimensional lattice polygon integer decomposition property, proved next in exactly needed form. Hence exact arithmetic predicate for the supported sign class, no balancing assumptions or unjustified fractional allocation. This includes perfect central allocation (where every slot load exactly H automatically) and arbitrary weights a,b.

**Lemma (dimension at most two).** A convex polygon with integer vertices in Z² admits a subdivision into unimodular lattice triangles (and lower-dimensional cases primitive segments/points), so whenever z∈cQ∩Z² it is a sum of c lattice points in Q.

Proof: For dimension2 triangulate convex polygon by connecting one vertex to nonadjacent vertices. For any lattice triangle, translate one vertex to0 and other integer vertices v_1,v_2. Its positive normalized area h=|det(v_1,v_2)| integer. If h=1 it is unimodular. If h>1 the sublattice Zv_1+Zv_2 has index h (integer determinant index fact, e.g. elementary integer row/column reduction). Thus a nonzero lattice point p exists in their half-open fundamental parallelogram {α v_1+β v_2:0<=α,β<1}, taking any other lattice coset and subtracting integral v_1,v_2 multiples. If α+β<=1 then p is a nonvertex lattice point of triangle; else v_1+v_2−p is nonvertex lattice point in triangle (sum of nonnegative coefficients <1). Subdivide triangle along that point into 2 or 3 positive-area triangles. Each smaller positive normalized area strictly less h (their sum h). Recursion terminates, producing finite unimodular subdivision. Adjacent subdivisions need not match their edge subdivisions for this argument: each covers its original triangle, enough for point membership. Choose a unimodular triangle containing z/c in Q, with integer vertices p_0,p_1,p_2. Write
    z=c p_0+λ(p_1−p_0)+μ(p_2−p_0),
where λ,μ>=0, λ+μ<=c. Because basis differences unimodular and z−c p_0 integer, λ,μ are nonnegative integers. Thus c−λ−μ copies of p_0, λ copies p_1, μ copies p_2 sum exactly z. Each vertex lattice point in original Q. For dimension1 split segment into primitive segments by divisions using gcd of two coordinate differences. z/c on one such segment; integer z−c p_0 along primitive difference implies scalar coefficient integer (Bezout), yielding two endpoint multiplicities. Dimension0 point obvious. Empty none. This proves lemma. All integer points in Q also lie in original real constraint polygon (convex), hence Q∩Z²=T. Applied to c Q, true slot allocation exists with at most three distinct count-pair types (at most two in dimension1), c copies total, no per-slot search needed. Nonempty physical proof follows §1.

## 3. Small exact integer hull construction via residues, no large polygon enumeration

Avoid enumerating all X×Y lattice pairs. Set g=gcd(a,b), A=a/g,B=b/g, both positive. Work in orientation with A<=B by interchanging x/y, a/b, X/Y, u/v if needed. For each residue r=0,...,A−1 with r<=Y, write y=r+A t, integer t≥0, t<=floor((Y−r)/A). Then b A/a=B exactly. Thus the floor/ceiling affine in t on each residue.

Lower: K_r=floor((H−b r)/a) exact integer (floor for any sign). Top x bound
    f(t)=min(X, K_r−B t).
Feasible t interval [0,min(floor((Y−r)/A),floor(K_r/B))], because require f(t)>=0; skip if empty. At each such integer t all integer x=0..f(t) feasible. The top is constant X until integer t<=floor((K_r−X)/B), thereafter affine K_r−B t. Thus to generate convex hull of ALL points of this residue, take t at its two feasible integer endpoints and the two adjacent transition indices floor((K_r−X)/B), floor((K_r−X)/B)+1 if inside feasible interval. For each selected t include both bottom (0,r+A t) and top (f(t),r+A t). Justification: each actual integer point is convex combination in its vertical segment; bottom endpoint locus affine in t, top endpoints on at most two affine ranges whose endpoints are among selected t. Hence every such point lies in convex hull of these at most eight actual selected integer points, and converse containment obvious. Even when cap inactive or break outside feasible interval, endpoint selection suffices.

Upper: K_r=ceil((H−b r)/a) exact. Bottom x bound
    h(t)=max(0,K_r−B t).
Feasible t interval [max(0,ceil((K_r−X)/B)), floor((Y−r)/A)] (require h(t)<=X). Skip if empty. Include t endpoints plus transition-adjacent floor(K_r/B), floor(K_r/B)+1 if inside feasible interval. For each selected t include bottom (h(t),r+A t) and top (X,r+A t). Same argument bottom two affine ranges, top affine. All chosen points true feasible; hull exactly covers all integer points for this residue.

Take convex hull of union of at most 8A generated points. This is exact Q because every integer feasible point lies in its residue hull, and every generator belongs to T. In chosen orientation at most 8 min(a/g,b/g) candidates, regardless of c or the potentially huge caps X,Y,H. Standard integer cross-product convex hull (or elementary hull) yields exact polygon. Membership of rational average (u/c,v/c) is decided by exact integer oriented edge cross products after multiplying by c; point/segment endpoints and empty case separately. No floating-point rounding or F/width-wide enumeration. Existence is decided without triangulating entire large polygon; if explicit count-pair witness desired choose a triangle of polygon containing average, recursively subdivide as in lemma retaining only subtriangle containing average until unimodular, then recover at most three types and their exact multiplicities. No bound on this optional constructive descent's number of subdivisions beyond strict area decrease claimed here. Exact mathematical decision is small hull computation independent of giant slot count.

## 4. Consumed true rank / scope

For any actual three-type no-ordinary root, choose primary true C (or permute actual three active physical axes). Apply exact hull sign criterion. If lower passes, construct real C-supported slot rank raw by §1; if upper passes, construct actual full ambient. At perfect raw one passing allocation gives actual full rank/independence. No central allocation if hull predicate fails; actual general rank may still follow from noncentral heavy slot, different split, or genuine mixed perturbation. Complete arbitrary-order t0 TWO aux exact formula remains the required mathematical dependency inside each central slot, not replaced by convex arithmetic. This theorem removes earlier a|b restriction within CENTRAL same-sign slot pattern and does not claim arbitrary t0 THREE-aux classification or original ordinary AOP. No Lean/H3 and no finite witness computation.

