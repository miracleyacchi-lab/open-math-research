# Complete ternary marked exact rank for independent owner lists with at least three on each side: finite bounded cell reduction

2027-01-01 JST. Actual local theorem for *arbitrary dimensions and counts* in independent row/col owner chart. Finite proof kernel of 270 fixed small physical line/plane cell types, not enumeration of original formats or ranks. Every bounded kernel has a stored exact finite-field rank witness; symbolic tiling proves coverage of unbounded counts. Outside domain (row/col owner counts <3 or exceeding core dims) no inference. This theorem extends earlier divisible-extra-rectangle marked ternary source; includes t=0,1,2 with enough other aux. 

## 1. The theorem and actual conormal variables

Format (3,B,C), t ordinary full tangents, u ternary-axis radial auxiliary full fibers, v B-direction aux, w C-direction aux; m=t+w,n=t+v,p=B−m,q=C−n. Assume 3<=m<=B and 3<=n<=C. Then actual generic rank exactly
   min(3BC, t(B+C+1)+vB+wC+3u).
All owner/core physical labels independently variable, ordinary label shared row+col actual same x. With distinct row basis positions for t ordinary and w C-aux, distinct col basis positions for t ordinary and v B-aux, generic actual ternary x owner vectors (every three independent), no-radial conormal has:
- t ordinary diagonal cells zero;
- remaining constrained head m×n cells scalar on W_{ij}=x_i^perp∩x_j^perp, two different owners;
- m×q row strip cells plane W_i=x_i^perp, p×n col strip cells plane W_j;
- p×q freefree cells arbitrary 3 coordinates.
Thus true no-radial rank mC+nB+t=t(B+C+1)+vB+wC, exact literal cell constraints. Need ordered actual radial pure mark sequence each rank3 except possibly last1/2. Prefix/append yields all u. Same base derivation and actual strip plane summing as previous CP0845/ternary marked source.

## 2. Unbounded counts reduced to fixed small residue head groups

Split shared ordinary owner list into O_small of size t0 and O_large rest:
- if t<=2, t0=t;
- if t>=3, t0=3+(t mod3)∈{3,4,5}, <=t.
Then O_large size multiple3 (if nonzero >=3). Split extra row owners w into W_small of size w0, W_large rest, extra col v into V_small size v0, V_large rest, with all large sizes multiple3:
- if t>=3 choose w0=w mod3, v0=v mod3, so m0=t0+w0,n0=t0+v0 each in {t0,t0+1,t0+2}. 
- if t<=2 choose m0 and n0 in {3,4,5} congruent to actual m and n mod3 respectively. Since m,n>=3, these <=m,n, and w0=m0−t>=0,v0=n0−t>=0 are <=w,v; differences multiples3. 
Define I_small=O_small∪W_small (size m0>=3), J_small=O_small∪V_small (size n0>=3). Row head partition O_large, W_large, I_small; col O_large,V_large,J_small. Each nonempty group >=3. The only overlapping owner-label sets between row and col partitions are O_large in both and O_small in both small groups. All other cross rectangles disjoint-label.

## 3. Kill all non-small head cells exactly in groups of three

On O_large×O_large ordinary head off-diagonal, classical Gardner directed transitive triple theorem (source CP0845, t multiple3) gives complete packing; each actual pure mark supports 3 arcs + zero ordinary diagonal, kills3 independent variables. If O_large empty omit.
Every other head rectangle involving any large group has disjoint row/col owner labels, both side sizes>=3, at least one divisible3. Tile into actual 2×3,3×2,3×3 blocks (partition divisible side triples, other side pairs+optional triple). Exact nonzero determinant seeds from earlier ternary marked auxiliary source SHA208074350f86ae85d347b231e1c67c852e52454090d9fb199866297e2f3a27b8: 2×3 det−82, 3×3 det573151101810275067049547071488; transpose allowed. Actual marks entirely supported in their block kill all its cell variables, each prefix rank3. Use generic common x owner vectors: for every separate block fixed seed mark coefficients give polynomial nonzero rank condition on its distinct actual owner labels; each condition nonempty (its own convenient x), finite intersection with every-three-independent conditions gives common x. No need to force separate inconsistent x coordinates. 
Thus all head cells outside I_small×J_small killed with complete rank3 marks, remaining head exactly m0×n0 simple scalar-line grid with t0 genuine ordinary diagonals zero. Kill all freefree p×q cells now each by one physical basis pair mark rank3.

## 4. Kill strips except bounded remaining free coordinates

For a row head large group (O_large or W_large) size divisible3, at each free column divide its planes into triples of distinct owners, two actual sum marks per triple as CP0845: sum A+B then B+C, with planes W_i,W_j,W_k distinct, first rank3 leaves common W_ij line and second rank3 kills with W_k. Products supported that one free col and chosen rows, literal. Analogous every col head large group over all free rows. 
For remaining small group row owners m0>=3, partition q free columns into triples and last q0=q mod3 coordinates. On each triple of free columns, ALL planes along I_small can be killed in rank3 steps using:
- m0≡0: group triples within each coordinate.
- m0≡1 (>=4): leave one omitted owner plane per coordinate, group remaining triples; choose three distinct omitted owners across the 3 coords, two sum marks for that triple. Crossed cells already killed because one distinct omitted per coord.
- m0≡2 (>=5): leave two omitted owners per coordinate; choose same pair at first & third, disjoint pair at middle (four distinct owners), group remaining within coord triples; form two triple-plane groups using both first plus one middle, both third plus other middle. First sum within same coord then connect to distinct owner in middle; crossed cells already killed (omitted pairs disjoint). All ranks3. 
All these sum marks actual pure products: same coord sum uses row-basis sum times that col; across coords use row sum and col sum, crossed variables zero. No head or freefree pieces in same orientation. This exactly CP0845 strip method in a distinct owner set, no new dependence. 
Analogously for small col owners n0>=3 partition free rows into triples and last p0=p mod3, kill full triple groups. Leftover strip variables only I_small×last q0 free cols (plane) and last p0 free rows×J_small (plane). All completed blocks zero separately; none reserves additional unresolved variables. 

## 5. Fixed finite actual kernel and proof certificate

Remaining exact conormal is literal line/plane cell model on rows of size m0+p0 and cols n0+q0:
  I_small×J_small scalar lines except t0 shared ordinary diagonals zero;
  I_small×q0 free col planes; p0 free row×J_small planes;
  freefree ZERO (already killed).
Dim D=m0 n0−t0 +2m0 q0+2n0 p0. No coupling of distinct cell variable coordinates (all prior full block eliminations rank exact). New pure products supported only these rows/cols evaluate this true remaining subspace exactly. Every original arbitrary profile in theorem reduces to one of following finite explicit inputs:
- t0=0,1,2: m0,n0 independently in {3,4,5}.
- t0=3,4,5: m0,n0 independently in {t0,t0+1,t0+2}.
- p0,q0 independently in {0,1,2}.
Transpose B/C if needed to choose (m0,p0) lex <=(n0,q0). Each t0 has 9 possible row/col pairs individually, unordered with repetition 45, total 270. This is the entire finite residue kernel, not a bounded-box shape experiment. 
For each input use actual integer owner x vectors with labels 0..m0−1 on rows and shared first t0 then extra labels m0..m0+n0−t0−1 on columns. Scalar cell direction cross(x_i,x_j); plane basis (-x_i[1],x_i[0],0),(-x_i[2],0,x_i[0]) (first coordinate nonzero in stored seeds), correct annihilator. Actual pure mark coefficients Y_i,Z_j give 3 coordinate evaluation rows with entry Y_i Z_j times that literal direction coordinate. For each input stored witnesses.json record all physical x,Y,Z integer factors, number s=ceil(D/3) actual marks, GF1009 rank of all rows D and first 3*floor(D/3) rows equal that number (so every earlier prefix full rank3). All 270 records verified, no unresolved. The separate verify.mjs reconstructs actual matrix from inputs and checks exact finite-field elimination using independent column-major pivot implementation (generator used row-major). Nonzero mod-p minors imply integer determinant minors nonzero, hence same over characteristic0. Expected parameter dimension D gives upper. These are genuine actual pure mark evaluations, not arbitrary independent matrix entries. 
For each original arbitrary shape choose its one residual kernel witness's Y,Z support coefficients. Its x seed proves nonempty polynomial minor opens in those actual owner variables; intersect with earlier disjoint rectangle block rank and every-three-independent openings. Thus final SAME generic x works on all the physically supported pure mark blocks, with compatible shared ordinary labels. Finite field x seed does not constrain earlier blocks. Then every removed non-small block rank3, residual ordered marks rank3 except last possible1/2. This proves theorem for u prefixes or append. No testing of original large shapes needed. 

## 6. Scope and dependencies

The theorem gives true expected mixed rank for ternary when 3<=m<=B,3<=n<=C (including previously unproved arbitrary extra counts not divisible3 and ordinary count0,1,2). It does NOT assert rank for m=1,2 or n=1,2 (strip structures can differ), nor m>B or n>C (coordinate chart not independent), nor arbitrary marked higher-width. Some marked ternary nodes outside gate are genuinely defective; don't extrapolate. AOP all-format closure not claimed; the purpose is exact recursive marked leaf for arbitrary original dimensions. 
Sources CP0845 Gitd50ae915ca18ebaa24239f72b8c7d557923d124a sourceSHA b3ab22cd3c7251bf831558f5bf0fac63adc820f8429d7895c44fbd5003fefca4 (Gardner transitive packing and actual strip planes); earlier disjoint rectangle seeds SHA208074350f86ae85d347b231e1c67c852e52454090d9fb199866297e2f3a27b8, exact integer determinant verification. Independent peer review requested for unbounded symbolic partition and exact bounded kernel witness reconstruction/replay. No H3/Lean changes. 

