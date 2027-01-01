# Exact mixed ternary group rank by actual directed-triple cells and strip-plane packing

2027-01-01 JST. New local width-three mixed tangent theorem for arbitrary t>=3 own marks up to the smaller core dimension, and its combination with the independently audited binary mixed pair rank into exact same-sign critical partition gates. Uses a classical combinatorial design theorem, not a finite tangent enumeration. No general mixed-sign resolution claimed. No publication novelty claim for any overlap or for the directed packing/splitting theorems.

## 1. Statement

Over an algebraically closed characteristic-zero field, let A,B,C have vector dimensions 3,B,C, and 3<=t<=min(B,C). For any s>=0, the span of t generic actual full Segre affine tangent spaces together with s generic actual first-factor partial arm spaces A⊗y_l⊗z_l has exact rank
    min(3 B C, t(B+C+1)+3s).
All own and external core factors and own first vectors are physically unrestricted (the convenient specialized witnesses below prove nonempty rank opens). These are actual triple-dimensional first-axis fibers over pure products, not arbitrary generic 3-dimensional subspaces. We do not assert the formula for t<3 or t>min(B,C). It includes t=3,4,5.

## 2. Exact conormal at own diagonal marks

Choose t own vectors x_i=(1,lambda_i,lambda_i^2) with distinct lambda_i, y_i=e_i in B and z_i=e_i in C, indexed i=1,...,t. Every three different x_i are independent. Put p=B-t, q=C-t, and let respective head and core coordinates. A conormal is an A^*-valued bilinear form H vanishing on these t actual full tangent spaces. Direct cell equations give:
- all head diagonal cells zero by full A-arm;
- a head off-diagonal cell (i,j), i≠j, lies in the line W_ij=x_i^perp∩x_j^perp, spanned by
      w_ij=(lambda_i lambda_j,-(lambda_i+lambda_j),1);
  the reverse cell (j,i) is a SEPARATE scalar variable despite W_ij=W_ji;
- head i by any C-core coordinate is an arbitrary covector in plane W_i=x_i^perp (2 free scalar variables, independent for every such cell);
- any B-core coordinate by head i likewise plane W_i;
- core×core arbitrary A^* (3 scalar variables per cell).
All conditions independent by actual head-cell support. Total Cdim=t(t-1)+2t(p+q)+3pq = 3BC-t(B+C+1), so own full tangents independent. We will choose actual external pairs (y,z), evaluating the three coordinates of H(y,z); construct an ordered list of floor(Cdim/3) marks each imposing exactly 3 new scalar constraints, followed (only when needed) by one last mark imposing the remaining 1 or 2. Truncation gives all smaller s, arbitrary append gives all larger s, no need numerical scan.

Elementary geometry used throughout:
- If i,j,k distinct, w_ij,w_ik,w_jk independent in A^* (dual basis relative to independent x_i,x_j,x_k, up to scalars).
- Planes W_i and W_j span A^* for i≠j, intersection W_ij. For distinct k, W_ij has zero intersection with W_k (because all three x independent).
- Two different head lines sharing an endpoint, e.g. W_uv,W_uw, independent for distinct u,v,w.

## 3. A classical directed-packing theorem consumed exactly

A directed complete graph on t vertices has arcs i->j for each i≠j. A transitive triple [a,b,c] consists of a->b,a->c,b->c with a,b,c distinct. Robert B. Gardner, "Optimal Packings and Coverings of the Complete Directed Graph with 3-Circuits and with Transitive Triples," Congressus Numerantium 127 (1997), 161–170, Theorem 2.1 printed p.162, primary scan https://faculty.etsu.edu/gardnerr/pubs/C15.pdf (PDF pageno1), directly checked by reading the page image, states the maximal-size transitive triple packing of D_t leaves zero arcs for t congruent 0 or 1 mod3, and exactly the two reverse arcs of a directed 2-cycle for t congruent 2 mod3. This is existence by its direct constructive proof, not merely divisibility necessity. For exact decomposition the paper cites Hung–Mendelsohn, Directed triple systems, J. Combin. Theory Ser. A 14 (1973), 310–318. Gardner's t=6 exception mentioned in the neighboring text concerns cyclic 3-circuits, NOT transitive triples. Theorem 2.1 has no such exception, valid for all t>=3. At t=3 the two opposite transitive orders give full decomposition; at t=4 the theorem gives full; t=5 leave a reverse pair. We use only this transitive arcs theorem, NOT any unverified cyclic-design inference.

Given an actual directed triple with arcs a->b,a->c,b->c, use actual pure mark
    y=e_a+e_b, z=e_b+e_c.
Its support contains exactly those three off-diagonal cells plus head diagonal (b,b), already zero. Their line directions w_ab,w_ac,w_bc independent, so exactly their three scalar cell variables eliminated jointly by its 3 actual A-arm coordinates. Different packed triples have disjoint arcs and no nonzero extraneous cell support. Thus apply ALL packed triples (except one deliberate change below in t=2 mod3,p=q=0 case), and fill all head off-diagonal variables except the possible two reverse arcs. These operations never touch strips or core. Also place one actual pure core-basis product at each core×core cell to eliminate its 3 variables. Those operations touch no other variables.

## 4. Strip elementary groups and exact physical coupling

A plane variable means one cell valued in W_i for its head i, on either head×core or core×head strip. If three free plane variables A in W_i, B0 in W_j, C0 in W_k have distinct heads and can be accessed by two pure marks evaluating their sums A+B0 and B0+C0 modulo already killed variables, these two marks have rank exactly 3 each. Indeed first enforces A=-B0 in W_ij, leaving a single common-line variable from the first pair; second then kills it and all W_k because W_ij⊕W_k=A^*. Thus total 6 independent rows. For two planes W_i,W_j distinct heads, first sum mark gives3, leaves one line; one individual cell mark then kills last1. One isolated plane is filled by one individual cell mark giving2.

We now specify the actual pure products for every sum use:
- two cells in SAME column of head×core (different head i,j), y=e_i+e_j and z=that core basis coordinate; exactly their two plane variables. Transposed for SAME row of core×head.
- two such head×core cells (i,v),(j,v') in different core columns with distinct heads, use y=e_i+e_j,z=v+v'. This evaluates their sum modulo crossed strip cells (i,v'),(j,v). We only use when those crossed cells already killed by own column matchings.
- two core×head similarly.
- one head×core (i,v) and one core×head (u,j), use y=e_i+u,z=e_j+v. Besides desired two planes, support has head×head (i,j) and core×core (u,v). We only use such pair after all head and core cells killed (in the t=2 mod3 case first process its head leave as below). Thus exact sum on residual kernel, no assumption of independent generic coefficients.

These two-mark group arguments use only ranks on the residual conormal kernel; previously eliminated variables may appear in some marks but remain zero there. No actual marks reused or extra dimensions counted.

## 5. Cases t mod 3, including all leftover repairs

Let N0=p+q number of literal core strip coordinates (each carries t independent planes before strip processing).

### t≡0 mod3
For each core coordinate independently, group its t head planes into triples, use two actual marks per triple as in §4 with same column/row. All6 per triple. No residual head arcs by Gardner, no leftover strips, all variables removed in blocks of3.

### t≡1 mod3
In each literal core coordinate leave exactly ONE selected head plane unmatched, group the other t-1 into triples and use the two actual marks of §4. Selected omitted heads can be chosen arbitrarily per coordinate.
Partition the N0 leftover planes in groups of 3 across distinct core coordinates, with 0,1,2 remainder. In each group choose omitted head indices distinct (e.g. 1,2,3). Two marks evaluating successive sums of triple planes, using §4 across different coords or opposite strips, kill6. For same-orientation different coordinates crossed terms already killed because only one omitted head per coordinate and heads differ; for mixed orientations head and core already zero. If remainder2 choose distinct omitted heads, one sum mark gives3 and one final single mark gives1; if remainder1 single final mark gives2. All remaining ranks3 up to last1/2. This also handles N0=0. No t=4 exception.

### t≡2 mod3 with at least one core coordinate (p+q>=1)
Here t>=5. Gardner head leave consists two opposite arcs u->v and v->u with the SAME line W_uv but different scalar cells. Choose one distinguished actual core coordinate, on either side; if needed transpose B,C for the description. In that chosen head×core column z=w, leave two head indices i,j distinct and outside {u,v}. Group remaining t-2 heads into triples, removing their strip vars as usual. Reserve the other two planes W_i(phi_i),W_j(phi_j) at the distinguished coordinate. Now mark
    y=e_u+e_i,z=e_v+w
fills the head leave u->v plus distinguished plane at i: extra cells (u,w) already killed and (i,v) already packed; W_uv⊕W_i=A^* since i not u,v. Exactly3. Second mark y=e_v+e_j,z=e_u+w fills reverse arc plus remaining plane W_j, again3. If distinguished coordinate on Bcore, transpose both marks, with two reverse arcs interchanged. Thus both head leave scalars removed jointly with these 4 leftover strip dims, 6 rows in two marks. Importantly we did NOT try to obtain independent 2 rows by evaluating the reverse lines alone. All head/core now killed.

For every other actual core coordinate leave TWO omitted head planes, group other t-2 heads into triples. Group these remaining *coordinates* in triples A0,B0,C0, with last1 or2 coordinates possible. For each triple choose omitted heads {i,j} at A0 and C0, and disjoint pair {k,l} at B0 (four different head indices, available t>=5). Form group of three planes from both omitted at A0 and the k plane at B0; form another from both at C0 and l at B0. Within each group use two marks: first sum of planes of same coord, second connects one of those to the plane at B0. If they are of same orientation crossed cell terms already killed, since omitted head sets disjoint between involved coordinates; if on different sides head/core cells killed. Thus both groups give6 each. The two groups involve no overlapping remaining planes (other than already eliminated crossed variables), though their B0 coordinate shared. For a last single coordinate, its 2 planes give3+1 in two marks. For last two coordinates, assign disjoint omitted pairs, group both of first plus one at second by two marks, then final plane at second gives2. This kills all non-distinguished strips with only permitted single final incomplete rank mark. No t=5 exception.

### t≡2 mod3 with no core coordinates (p=q=0)
All variables are head off-diagonal lines. Need handle reverse-pair leave when cannot combine strips. Do NOT place one mark on every packing triple and then try to fill both reverse lines in one mark. Choose a packing triple containing u (an endpoint of leave u↔v) and two other indices i,j neither equal v. Such triple exists since t>=5 and an arc between u and another index is covered, while no packed triple contains both u,v (it would use one missing arc). Leave that triple UNPROCESSED for the end; process all other triples first. Residual exactly its 3 arcs and the two reverse leave arcs, 5 scalar variables.

If u is source or middle in this triple, label the other indices i,j so arcs include u->j,i->j, and the third is either u->i or i->u. Mark y=e_u+e_i,z=e_v+e_j evaluates residual u->v, u->j, i->j and a previously killed cross i->v. These three directions independent: w_uv,w_uj span W_u (different heads), w_ij outside W_u. Rank3. Remaining reverse v->u and third arc u->i or i->u have independent head lines (share endpoint u with distinct other head). If third u->i use y=e_v+e_u,z=e_u+e_i, cross v->i killed, diagonal zero. If third i->u use y=e_v+e_i,z=e_u. Thus final mark rank2. If u sink, transpose all these marks, since transposed head graph reverses arcs and w_ij unchanged. This yields 3 then2, exactly correct residual total5. No loss of final rank even for t=5 and B=C=t.

Every case constructs actual external pure pairs with sequential residual rank increments 3 except possibly one last 1 or2. The order first head/core, ordinary strips, then coupled leftovers ensures any cited crossed-cell variable already zero. These are one physical tuple per rank witness, not separate E-matrix assignments. If no residual variables remain no further mark needed.

## 6. Generic exact rank for every auxiliary count

At the chosen own diagonal witness and fixed ordered external pure products, the t own full tangent map has parameter rank and the external sequence kills conormal dimensions in blocks of3, last possibly smaller. To realize ANY nonnegative s, take exactly first s products if fewer than saturation list, and append arbitrary additional pure pairs if more than saturation. Rank nonzero minors persist as unrestricted actual own and external factors vary over their irreducible product space. Universal upper parameter bound and ambient dim give exactly min(3BC,t(B+C+1)+3s). In particular the proof is not a statement of arbitrary generic linear constraints: every degree-three row-rank uses actual first-factor pure fibers over actual sums of head/core basis vectors. This includes all t>=3<=min(B,C), no use of known defective min3 own rank beyond this range.

## 7. Actual global same-sign partition into width 2 and 3 (any axis)

Use a chosen split vector dimension a>=2 and other dimensions B<=C (axis permutation arbitrary), ell=B+C-2, M=BC. Let u binary pair groups and v ternary groups, 2u+3v=a. Assign t_i own actual labels in group of width d_i in {2,3}, with
    d_i <= t_i <= B,   sum_i t_i=R.
The exact projection of actual tangent span into a group is its own full mixed local tangents plus first-arm fibers over all other R-t_i core labels (foreign B/C arms stay in their own first-axis group). By independently accepted CP0813 for d_i=2 and THIS local theorem for d_i=3, true local rank
    min(d_i BC, t_i(d_i+B+C-2)+d_i(R-t_i))
      = min(d_i BC, d_i R+t_i ell).
Each local rank condition a nonempty open in the SAME unrestricted supported-split actual factor family, with each label's B/C factors free and its first vector in assigned group. Their finite intersection gives actual simultaneous ranks as in AOP original Thm3.4/3.5 same-sign splitting. The actual total tangent span is the direct sum across groups because each full A-arm freely splits into all group directions and own B/C arms are local. Thus global rank sum of displayed local ranks in this witness; if all groups subabundant at requested R the full parameter rank is attained, if all superabundant ambient full. No use of mixed-sign upper/lower inference.

## 8. No-enumeration arithmetic planner for both true critical ranks

For label count R with H=BC-R>=0 and R>=a, define
    P_d=min(B,floor(d H/ell)), Q_d=max(d,ceil(d H/ell)), d in {2,3}.
Lower at subabundant R: choose u,v nonnegative integers with 2u+3v=a and
    used types have P_d>=d,  a<=R<=u P_2+v P_3.
Then choose integer populations in [d,P_d] summing R, always possible by consecutive increments; each group truly subabundant, local theorem gives independent. Upper at superabundant R:
    used types have Q_d<=B,  u Q_2+v Q_3<=R<=(u+v)B,
giving same consecutive population fill in [Q_d,B], every group full. Apply at literal m=floor[N/(a+ell)] and r=ceil[N/(a+ell)] separately; m,r may use completely different axis permutations or group profiles. If both actual criticals proven, all ranks by deleting/appending. Perfect case one actual full/independent rank suffices. Nonperfect strict prior V24 PAPER ceiling remains separate only where not directly obtained. No strict upper used on square.

Allowable v are integers 0<=v<=floor(a/3) of parity a. Put u=(a-3v)/2. The lower capacity u P2+v P3 affine in v, maximum at appropriate interval end (coefficient 2P3-3P2). The upper min u Q2+v Q3 affine in v and max (u+v)B=(a-v)B/2 also affine. Solve these linear inequalities over v then choose parity-allowed integer; if a type invalid force its group count zero and use the endpoint if integral. No exhaustive partition enumeration at any dimension. This permits odd axes without compulsory one-dimensional own block and complements the earlier width2/optional singleton and mixed-sign transfer gates. It does not prove general mixed signs unresolved by these affine conditions.

Arithmetic illustration (7,9,13) sorted, true m30,r31. At upper use split axis a=13, B=7,C=9, ell14,H=63-31=32. Two binary groups own 5 each, three ternary groups own 7 each, total 31 and widths 4+9=13. Each binary 2R+5ell=132>=2*63; each ternary 3R+7ell=191>=3*63. Thus actual full upper 819 from new local source without prior strict PAPER. The lower is not claimed by this illustration; any already-known proof overlap not counted. The purpose is a finite genuine condition for arbitrary min and any axis, not a count of newly solved formats.

Sources: R.B. Gardner, primary Theorem2.1 p162, https://faculty.etsu.edu/gardnerr/pubs/C15.pdf; primary citation Hung–Mendelsohn 1973 p169 ref3. Abo–Ottaviani–Peterson same-sign split Thm3.4/3.5 https://arxiv.org/pdf/math/0607191. CP0813 immutable 06d1b8964a768d493e4f1114fd8f184264c9cbad binary local proof SHA87eba4a70be7b7f56f5b49ab4fa7acb9392cb54b270d55acb81518b8c513f687. External combinatorial design theorem explicitly a mathematical dependency to formalize later; exact rank geometry and strip constructions proved here. No Lean claim, no H3 changes, no all-AOP claim, no individual format scan. Independent audit requested.
