# Arbitrary h genuine both-core multiple-owner rows and columns via complete grid class blocks, with exact balanced quota degeneration

2027-01-01 JST. Generalizes one-core multi-owner chart and width4 bridge chart to actual owner grids in both core factors, for arbitrary h and even parity quota condition. Purely symbolic, no finite determinant search. Independent review requested. Produces ordinary perfect unbounded denominator/minimum family with t>2A and t>2B (both cores multiple owners). No full AOP or Lean.

## 1. Exact marked sufficient gate (physical grid allocation)

Format (h,M,N) h>=4 (M,N arbitrary, ordered optional), t ordinary actual tangents, u arbitrary genuine first-axis radial pure-core fibers, zero other auxiliary types. Write t=h n+r, r,l=h−r>=2, n>=1. Let L=M+N−2=2h f for positive integer f satisfying
 2l+1 <= f <= n+1.
Coordinate classes r HIGH size n+1, l LOW size n. Partition SOME classes into disjoint same-type blocks G of size p_G=a_G b_G≥2, a_G,b_G positive integers, p_G<=h−1. Remaining classes ungrouped singleton blocks. Fix identical grid arrangement of p_G classes in a_G×b_G table for each G. Choose c_G integer between0 and n_G (common class size). Create c_G disjoint physical components of that complete bipartite grid, each taking one actual ordinary owner label from each class in G, each edge owner at assigned class position. Standalone remaining labels each isolated single-single edge. Thus occupied M rows and N cols counts
 M_own=t−Σ_G (p_G−a_G)c_G <= M,
 N_own=t−Σ_G (p_G−b_G)c_G <= N.
Leave remaining coordinates free. Need one wholly ungrouped coordinate class g0; choose one of its isolated ordinary labels as designated row0,col0. Within each HIGH/LOW type every block size <=half that type class count (including ungrouped block size1); this gives legal derangement. Require global maximal occupied row degree plus maximal occupied col degree <=h:
 Pmax=max(1,max_{G:c_G>0} b_G), Qmax=max(1,max a_G), Pmax+Qmax<=h.
These are conditions of a finite class/row allocation arithmetic, not arbitrary existence or fractional relaxation. 
Then exact generic affine rank is min(hMN,t(h+M+N−2)+hu). Multiple owners can be in BOTH cores and arbitrarily many up to stated grid size/degree gates. No requirement t<=either M or N, and no assumption t<2M/B. Current parity even, BOTH type counts >=2 and f range, no arbitrary odd quota or graph structure outside this gate asserted.

## 2. True simultaneous multiple-owner ordinary perturbation and exact independence

Place actual ordinary core y,z at basis edges of disjoint complete bipartite components from §1, generic actual x_l any h distinct independent. Distinct owner centers (one edge label per cell). For each occupied row r with degree P_r choose distinct scalar rates τ_i of its owner labels i and perturb y_i=e_r+η τ_i e_0. For each occupied col c with degree Q_c choose distinct σ_i and perturb z_i=f_c+η σ_i f_0. Singleton degree1 choose rate0. Designated row0,col0 owner standalone unchanged. H(y,z) first-axis h-dual conormal. Ordinary actual A-arm H(y_i,z_i)=0, B-arm x_i^T H(y,z_i)=0 ∀y, C-arm x_i^T H(y_i,z)=0 ∀z.
If owners i,k share row, at z_i the own A-arm zero and k C-arm imply
 x_k^T H(y_k−y_i,z_i)=η(τ_k−τ_i) x_k^T H(e_0,z_i)=0.
Thus for EVERY ordered i≠k in same row, true extra equation x_k^T H(e_0,z_i)=0 when η≠0, regardless simultaneous variation in z_i. Transpose: for every ordered i≠k in same col, actual x_k^T H(y_i,f_0)=0, valid regardless varying y_i. Append all these polynomial linear rows as genuine consequences, specialize η0. This extends earlier bridge and one-core multirow derivations, no independent fabricated constraint.

At η0 ordinary conormal nonowned cell (row R,col J) annihilates all actual P_R row owners plus Q_J col owners, which are distinct unless owned cell. Here free row/col degree0. Because P+Q<=h, gives dimension h−P−Q independent; owned cell zero. Before added rows total raw conormal
 hMN−t(M+N)−Σ_owned(h−P−Q)
 = hMN−t(h+M+N−2)+Σ_rows P(P−1)+Σ_cols Q(Q−1).
This uses distinct owner labels and actual separate cell coordinates, not generic rank approximation. Need precisely that many independent extra equations.
For a complete grid component of a rows,b cols,p=ab owners, at designated row0×one of its b column coords, ordinary cell annihilates x0 plus its a col-owner vectors. For every one of these a owners i, row-perturb extra rows impose all other b−1 owners in i's own row (disjoint across a rows). Union added owner vectors = all OTHER p−a labels of same grid. Thus row0×this col annihilates x0 and ALL p grid owners, dimension h−p−1 because p<=h−1 and actual any-h independent. Exactly p−a=a(b−1) independent extra scalar equations. For its b cols total p(b−1). Similarly every grid row at col0 annihilates x0 and all p owners, exactly p−b extra each, total p(a−1). All these row0/col0 cells respect disjoint grid labels, not shared across components, distinct from row0,col0 owned; no duplicate between row and col families. Their total (p(b−1)+p(a−1)) equals required Σ P(P−1)+Σ Q(Q−1) on that component. Standalone edges add none. Thus augmented independent cell conormal dimension EXACT raw D=hMN−t(h+M+N−2). This proves true multiple-owner augmentation even when both factors simultaneously vary, tied actual labels and all derived rows independent. No assumption of old width4 packing or no shared row geometry.

## 3. Hierarchical x degeneration on fixed class grids; exact cancellation of omissions

Now on η=0 chart vary true first owner labels inside coordinate classes:
 x_{g,i}(ε)=e_g+ε^i e_{f_{g,i}}, i=1..n_g,
 targets f outside entire coordinate block G of source g (outside {g} if ungrouped). Target assignment below. 
Important geometric property: in each repeated grid component from a class block G, class table IDENTICAL. Thus row class subset (grid row) and col class subset (grid col) from SAME block intersect in exactly ONE class. Within same component row/col intersection is actual occupied edge killed. Between different components of same block, exactly one repeated class, corresponding to distinct ordinary owners from those components; if one side singleton, intersection at most one; different block sets disjoint. Therefore every nonowned cell's row/col label multiset contains at most one repeated class. 
For any two labels i<j of same class g, these occupy distinct actual M rows and distinct actual N cols (one per grid component or standalone). Two ordered nonowned cells (row_i,col_j),(row_j,col_i) each include those two actual owner constraints; on η0 chart for ε≠0 append the true difference quotient row (x_i−x_j)/ε^i=e_{f_{g,i}}−ε^{j−i}e_{f_{g,j}} to each. At ε0 excludes coordinate f_i beyond class-g duplicate. It is NOT already excluded by any other row/col class because all other owner classes in either row/col of repeated block belong to G, and target outside whole G. No extra constraints at off-different-class cells. Thus at this double specialization every nonowned cell has correct h−P−Q exclusions restored (one extra for the one duplicate if present), genuine independent coordinate supports. First augmentation row0×grid cols and col0×grid rows annihilate all distinct coordinate classes of entire grid plus ungrouped g0, so remain correct h−p−1 there; same-class pair rows cannot hit these repeated-label corrections (g0 class ungrouped, only labels standalone).
 
Exact scalar support before second extra rows: component k has n_k ordinary labels in distinct M rows and distinct N cols (one per component or standalone). Excluding them leaves (M−n_k)(N−n_k). Own zeros occur on remaining occupied cells. Every occurrence of class k in a complete a×b grid already excludes all own edges sharing its row or col; number a+b−1 (one common edge counted once). For different k occurrences these sets disjoint (different grid components). Thus already excluded own centers n_k+e_k, with
 e_k=Σ_{grid components containing k}(a+b−2).
Remaining own centers t−n_k−e_k removed, yielding base F(n_k)+e_k, F(n_k)=(M−n_k)(N−n_k)−(t−n_k).
First augmentation row0/col0 derived constraints remove EXACTLY e_k more coordinate-k positions: for each grid containing k, row0 against its b cols now excludes every class in grid; class k's own col already excluded but b−1 other cols not previously, so b−1 added exclusions. Col0 against its a rows similarly a−1. All distinct physical cells. g0 class ungrouped, e_g0=0, row0/col0 already excluded for that component. No other component loses k by row0/col0 augmentation. Thus exact base support F(n_k), IDENTICAL to independent owner quota formula. This cancellation is actual multirow/multicol graph arithmetic.

Each earlier local index i in class g now controls TWO ordered cells for each later j same class, all distinct nonowned (one per row/col pair), no previously excluded target outside G. Thus its extra omitted scalar positions count 2(n_g−i), i.e. indivisible item weight w=n_g−i positive, exactly as balanced owner degeneration. No overlap between extra same-class cells for different classes because any row-col grid intersection contains at most ONE repeated class. This fixed arrangement property is essential, not arbitrary graph matching.

## 4. Exact quota allocation with generalized f, both types ≥2, legal forbidden BLOCK derangements

Raw D=hMN−t(h+M+N−2), U=D/h=MN−t−(t/h)L integer. To balance each coordinate scalar support at U, desired received half-omission weight:
 (F(n_k)−U)/2 = n_k(n_k−1)/2 + (t/h−n_k)L/2.
LOW quota T_L+r f, T_L=n(n−1)/2; HIGH quota T_H−l f, T_H=n(n+1)/2 (since L=2hf even). Source class list weights1..n−1 or1..n, each item one target OUTSIDE forbidden source block. This quota formula now exactly independent of grid multiplicities via §3.
Within each type, need permutation of class labels to targets OUTSIDE their forbidden block. Hall: if subset of sources lies within one block G, its neighborhood all type labels not G, size >=|G|>=subset by max block<=half type gate; if subset spans >=2 blocks, every target is allowed by some source (disjoint forbidden sets), entire type neighborhood. Thus legal derangements respecting whole block in each type.

Every LOW source sends all its weights T_L to assigned LOW target. Every HIGH source sends to each of l LOW targets a disjoint pair of its own weights summing f (cross-type automatically allowed since blocks same-type), then all remaining weights to assigned HIGH target. Existence of l pairs requires only 2l+1<=f<=n+1: distinct unordered pairs 1+(f−1),2+(f−2),..., until smaller<larger give floor((f−1)/2)>=l disjoint pairs, every item <=n (f−1<=n). Therefore genuine integral items, no fractional splitting, high remainder nonnegative. All designated counts exact: each low gets T_L+r f, each high T_H−l f. This simpler allocation does not assume f≈n; it works down to f roughly 2l, allowing M,N much smaller than t. For each weight n_g−i choose target f_{g,i} by this assignment; last zero item any outside block (block<=half type ensures). Thus every scalar component has exact support U, since augmented omitted positions twice received weight. No parity repair needed since L even multipleh; odd or singleton types outside this theorem.

## 5. Actual common pure evaluation and two-stage transfer

At doubly augmented η0,ε0 chart independent scalar supports all size U; real/complex actual pure radial factor list of U pairs (y,z) can simultaneously invert every scalar eval: each component determinant nonzero polynomial by its coordinate-pure support witnesses, all evaluated on SAME actual factor product; finite intersection nonempty by irreducibility. Hence full raw conormal annihilated, rank h per ordered pure product. Any u prefix (or append after saturation). 
Actual deformation transfer in correct order:
1. At η=0 first-augmented chart, ε=0 added differences actual consequences for ε≠0. Nonzero rank minor persists at some nonzero ε; remove second added rows since implied, obtain corresponding rank lower on FIRST-augmented system alone (some minor, not necessarily same).
2. Fix these actual ε labels and true radial factors, vary η; nonzero rank minor persists at some η≠0 where first extra row0/col0 equations implied by original ordinary A/B/C arms. Thus actual original marked span lower equals min(hMN,t(h+M+N−2)+hu), universal upper matches.
All chosen physical y/z perturb and actual x labels actual points, no arbitrary row substitution. True nonempty unrestricted rank-open proves generic equality. Scope only class grid allocation, degree sum, even quota, both type counts>=2. No assumption arbitrary complete graph rank outside gate.

## 6. Perfect ordinary consumption and explicit unbounded h family with t>2A AND t>2B

Given sorted A<=B<=C, perfect R=ABC/S integer, ell=AB/S>=1 reduced denominator h, t=h ell integer. If (h,M=A,N=B;t;u,0,0) meets §1, then at u=R−t true local rank full by raw relation t(A+B−2)+hR=hAB. Need u≥0, true if C>=h (since R=t C/h and h divides C). Split actual largest C into width-h slabs, each owning t ordinary marks, outside chosen-axis arms true pure-core radial fibers. As usual finite intersection of actual local full rank-opens on common freely varying A/B core tuple, direct true span, ordinary R full and all ranks via removal/appending. This proof genuinely allows t to exceed BOTH cores; no independent head assumption t<=min core. 

Explicit unbounded denominator family:
Choose any integer h>=127 coprime to6 (h odd), positive integer v≡2 mod h with v>=1000h (e.g. v=2+mh,m>=1000). Set t=v²=h n+4, n=(v²−4)/h. Choose k via unique CRT residue
 k≡0 mod6, 2k≡3 modh
 (exists since h odd coprime6), and take largest such k<=3v/5. Then 3v/5−6h<k<=3v/5, hence v/2<k<=3v/5 because v>=1000h. Define
 d=k v,
 A=B=t−d=v(v−k),
 C=h(v−k)^2−2A+2.
A>0, A<t/2 (k>v/2) so t>2A and >2B. Sorted C>=A=B since
 C−A=(v−k)(h(v−k)−3v)+2>0
 (v−k>=2v/5,h>=127). S=A+B+C−2=h(v−k)^2 and AB=v²(v−k)^2, so ell=t/h exact reduced denominator h (v≡2, h odd). C divisible h because A=v(v−k)≡4−2k≡1 modh; R=t C/h integer. C>=h for v large. L=2A−2=2hf, f=(A−1)/h integer. Since A roughly0.4t and v huge, f≥2l+1 where r=4,l=h−4 (formal: f≥(2v²/5−1)/h≥400000 h−1/h>2h). Also f<=n+1 since A<t and n=(t−4)/h; integer f<=n+1 trivial.
 
Coordinate allocation for genuine multiple owners in BOTH cores:
- Four HIGH classes ungrouped, designate g0 one of them.
- l=h−4 LOW classes partition J=floor((h−4)/9) blocks of9, remaining ungrouped. Each block identical 3×3 grid (a=b=3,p9), size9<= half low total, h−1>=9; max row+col degree=6<=h. 
- Set total component copies across these blocks = d/6 integer (k multiple6). Feasible distribution c_G<=n because d<=3t/5=3(hn+4)/5 and capacity 6 J n, with
 6 floor((h−4)/9) >= (2/3)(h−12) = (3/5)h+(h−120)/15 >= (3/5)h+7/15,
 so 6Jn>=3(hn+4)/5 for n>=6 (here enormous). Choose c_G integers sum d/6 (greedy across caps n suffices). Every grid component replaces9 standalone rows and cols by3 rows/3 cols, reduces each by6. Hence actual M_own=N_own=t−6 sum c_G=t−d=A=B exactly. No free coordinate needed at all. Actual 3 owners per each multirow and multicol, arbitrary many components, one isolated designated high label. Both types>=2, legal derangements. Exact full local gate and ordinary slab as above. This is actual symbolic proof for arbitrarily large denominator h, minimum and t>both 2A,2B, not merely arithmetic or serial fixed-width experiments. May overlap other future/known methods; no external priority assertion.

## 8. Source locks and review

- Previous true simultaneous two-core augmented equations/bridge graph SHA1eff29d13f2c22bea3eb4fd522ff1309d213e43c7855dda3abaf3cc450541bbe; here complete grid components and p-owner extra counts generalized explicitly.
- Previous arbitrary-h multiowner one-core SHA9fa59acc321508d3da755a1ae91ab27bd8a4e608937593b7092a629c35132cb8 (hierarchical block-forbids and two-step transfer); now both axes class arrangement and cancellation proven here, not assume prior chart.
- Prior large quotient coordinate scalar support/rank-open method SHA f99e977fdf27751d3c577e51806dac4168df184eb98718f21732b52daf2d3c67; current f range and BOTH types allocation explicit, no singleton/odd extrapolation.
All mathematical symbolic, no new finite rank proof or previous seed replay. Independent math review requested of complete-grid graph exact perturb condition, every repeated class at most one and cancellation, legal weighted quota, correct two-stage deformation, explicit integer family. No arbitrary AOP global or Lean claim.
