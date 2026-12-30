# Extreme all-period actual lower rank with O(W) owner deletion, via graph banks and ordinary projected reserve
 
30 December 2026 JST. **New mathematical lower-bound candidate, independent audit required.** This achieves real ordinary near-critical independence without solving adaptive reserve coupling. It works with arbitrary reduced period, including W≪t, and gives bounded (core-dependent) owner loss for FIXED physical core if desired. It is NOT exact critical floor or full AOP. Uses:
- actual graph-bank + projected reserve pure span and differential decomposition, independent root PASS PARTIAL, AOP-ActualGraphBank-ProjectedReserve-PureSpan-ExactMixedRankDecomposition.md SHA256 1e1d7eaa28c544ca44b7af379154fa668bad931f624fd3f1fc380e7f666dd74e;
- generic Cauchy marker rank both signs, AOP-GenericCauchyMarkerTensorSubspaceRank-WronskiIncidence-BothSigns-20261230.md SHA256 95ba3ec06bda21b0f86ebc6cd1b172190e6cc40a50ac35d216c8e6f23b6818d6;
- a genuine exact **ordinary lower rank** theorem for projected three-factor linear min axis M in the strict balanced applicable format (e.g. fixed M≥161 independently accepted new lower, or min5/6 full lower). No ordinary⇒mixed claim: we choose projected p1 ordinary undercritical, then literally delete some full owner arms keeping their radial fibers, so the specific mixed state inherited as independent.

## 1. Scope
 
Actual physical retained Y product≥2 nontrivial factors, vector W (may grow or fixed), projective D≥M for a FIXED integer M≥3 that has genuine ordinary 3-factor floor nondefectivity at all needed strict sorted formats. Actual B dimension b→∞, D=o(b) (fixed D allowed). S=D+b−1,N=Wb. Let integer q=N−p with x=q/S in a fixed closed interval [x_min,x_max]⊂(1,M−1), with uniform strict gate
  inf_{x in interval} x(1−x/M)>1.
Also ensure projected residual strict balanced ratio by x∈(1,M−1): asymptotic b1/d_j≈x/(M−x), whose maximum ratio with inverse is <M−1 uniformly on such strict compact interval (x>1 gives (M−x)/x<M−1, x<M−1 gives x/(M−x)<M−1). In particular k≥2 fixed, q/S∈[k,k+1] choose fixed M>2(k+1)≥161 with verified pure lower. All p positive eventually: W≥2D≥2M, q=O(b), p≥(W−x_max−o(1))b. No W/b or reduced-period gate.
 
At d=ceil(p S/q), i.e. actual subabundant adjacent width for FIXED p, true ordinary rank
  p−C_M W
is independent eventually, with explicit coarse C depending M and x_min below (take actual integer loss formula if desired). Applies all larger actual d by embedding fixed lower rank and extending B-direction? Specifically extend the ACTUAL appended last dimension: given independent tangents of r points and their pure base radials independent, extra last directions add r independent pure radial slabs, so independence persists. No smaller-d or upper rank assertion. At actual critical floor of a format, take its p and d (pS≤q d); if d is the adjacent critical d above for this p, direct; if actual d larger than that adjacency, use monotonic extension. Hence true critical floor minus O_M(W) lower. Fixed Y gives constant loss O_Y(1), independent of widths. Exact q lower intended range only; no k growing or all AOP.
 
## 2. Chunk actual last space and discard fixed number of active labels per chunk
 
Set T=floor(S/(32M)); eventually T≥S/(64M)→∞. At d=ceil(pS/q), d/S=p/q+O(1/S), p/q≤Wb/(x_min S)≤W/x_min. Also d>T eventually since W≥2M and x_max<M−1. Partition actual last C_d into J=floor(d/T) disjoint coordinate subspaces, first J−1 dims T, last dimension in [T,2T−1] (if exact multiple, last T). So each actual chunk dim d_j satisfies T≤d_j≤2T≤S/(16M), total d. J≤d/T≤64M(W/x_min+1). 
 
Partition p actual original label identities into n_j owner labels per chunk by prefix rounding (n_j=lfloor p D_mathrm{prefix}/dfloor-lfloor p D_mathrm{prev}/dfloor), sum p. Then (|n_j-(p/d)d_j|<1), (n_j S≤q d_j+ S) from global pS≤q d. Also (p/d=x+O(1/d)) uniformly because d=ceil(p/x) ⇒0≤x−p/d≤x_max/d. Hence (n_j≥x d_j−x_max−1) and d_j→∞ so all n_j≫fixed M. 
 
In each chunk retain
  a_j=n_j−r0 active owners,   r0=4M+10
and mark the other r0 labels inactive globally (still simple entire last-axis fibers until final deletion). We will prove local MIXED independent rank with **all p original pure radial labels**, and only these a_j assigned active (last vectors supported in this chunk), in actual chunk width d_j. No split active owners across chunks, so intrinsic local generic rank opens combine; different bank sparse witness allowed for each chunk. Each chunk's ratio a_j/d_j→x uniformly. Local global slack:
  q d_j−a_j S≥(r0−1) S,
  q d_j−a_j S≤(r0+x_max+1) S.
This intentional finite owner deletion supplies block rounding slack, no adaptive reserve transversality needed.

## 3. Choose projected ordinary reserve strictly subabundant, inactive anchors and bank congruence
 
Fix one chunk, write a=a_j,d'=d_j. Pick integer (ellin[M,2M−1]) such that
  p1=a+ell ≡−q (mod M).
Exactly one choice in interval. These ell projected labels will be inactive simple anchors/others. Because a/d'→x≤x_max<M−1, eventually p1/d'<M−1/2 (even margin>1/2). Define actual reserve B1 dimension
  b1=ceil[p1(d'+M−2)/(M d'−p1)],
  S1=M+b1−2.
Then b1,d'→∞ (p1/d' bounded positive), so actual projected min factor M eventually. The asymptotic ratio b1/d'→x/(M−x), lying in strict balanced range as §1; if order b1,d' swaps, sorted ordinary theorem appropriate. Exact projected ordinary slack
  λ=M b1 d'−p1(S1+d')=(M d'−p1)(b1−b1^*)∈[0,M d'),
where b1^* pre-ceil. Thus p1 **full ordinary** projected actual owners subabundant at M×b1×d' and verified lower theorem gives generic independent full tangent sum. Includes every one of p1 labels as active at first witness; drop ell full base tangent contributions, retain their simple entire last fibers. The resulting exact mixed projected rank (p1 d'+a S1), since deleting columns from independent full tangent chart (keep radial fibers same) preserves independence; intrinsic generic open depends only a actual active last vectors and all p1 base pure labels. No independent conjecture of generic mixed rank.
 
Reserve b1 small enough: for large d', d'≥M and p1/d'≤M−(1/2), b1^*≤2M(d'+M−2)≤4M d', hence b1≤ S/4+1 by chunk bound; even if stronger margin choose smaller. Since D=o(b), S∼b, b0=b−b1≥b/2 eventually, B1≥M and actual S1<S. Let q1=M b1−p1>0, q0=q−q1, extended marker U dim u=b0+H=S−S1, H=D+1−M≥1. q0 ≡q+p1≡0 modM, L=q0/M integer. Ordinary projected mixed gap
  q1 d'−a S1 = λ+ell S1,   0≤ this < M d'+2M S1≤3M S.
Therefore marker gap
  q0 d'−a u = [q d'−a S]−[q1 d'−a S1] ≥ (r0−1−3M)S>0.
Also gap at most (r0+x_max+1)S. Thus q0/u = a/d'+O(S/(u d')) = x+o(1) uniformly, because u≥b0≥b/2 and d'→∞. In particular 0<L<u and M(L/u)(1−L/u)>1 by compact strict gate. Marker Cauchy rank theorem applies (generic two scalar arrays graph derivative by specialization c=a), giving actual independent a u marker tangent directions after radial quotient. No rounding congruence residual, because owner deletion supplies ample slack both blocks.

## 4. Actual physical original marks and local rank witness
 
Use graph-bank projected reserve exact-pure-span lemma with physical Y generic D+1 core covectors gα (M), h_β (H), finite projection to projective D. p1 projected pure labels independent by ordinary full tangent theorem; among ell≥M inactive simple labels choose M generic with independent G factors and B1 factors (possible b1≥M). Independently change projected coordinate bases to align these anchors exactly eα^G⊗eα^A, A⊂B1 dimension M, others R. Projected B1 vectors span B1 generic (p1≥b1). Actual finite core projection choose unramified reduced fibers over all finite g_j targets (g,h=0), pure reps span K⊕g_j via D-section Koszul. Construct F1=P1^⊥ true projected reserve conormal, F0 graph-bank true covectors with Lα generic equal L in U*. Actual derivative marker arrays a_i=g(y_i), c_i=m_A(b_i) generic independent on projected active G×B1 tuples, marker rank nonempty open by specialization c=a to Cauchy theorem, projected residual mixed rank generic via ordinary deletion. Both opens on same irreducible unrestricted projected tuple after inactive anchor coordinate change (active generic still), hence intersect. 
 
Actual F=F0⊕F1 dimension q0+q1=q, pure kernel exactly spanned by actual Y×B reps by graph lemma: coupled block Lα kernel lifts using diagonal anchors, projected P1 lifted h=0 fibers, K and free J corners span. Active a projected labels independent ⇒ choose actual physical lifts independent, extend to basis of P=F^⊥ of p distinct actual pure radials with other labels simple. Assign requested original identities for active and inactive labels. Actual tangent derivative unramified splits marker U and projected ordinary S1 after removing duplicate radial, disjoint dual bank targets F0,F1. Local reduced tangent rank a u+a S1=a S independent, full mixed tangent p d'+a S. Exact nonempty intrinsic rank open in unrestricted actual p radial tuple and local a last vectors; no need actual same specialized P across chunks. All actual pure radial count and baseline independent. 
 
Intersect finite local generic opens for each chunk on common unrestricted actual p tuple and each disjoint chunk's separate active last vectors. Because local last subspaces disjoint, reduced tangent images add independently; full mixed rank
  p d+(sum a_j)S =p d+(p−r0 J)S.
All inactive labels contribute only simple entire last fibers. Remove all inactive labels and their simple fibers; remaining full pure tangent spaces independent, actual ordinary subabundant rank p−r0 J. Exact loss r0 J ≤ (4M+10)·64 M(W/x_min+1), which is O_M(W) uniform and bounded for fixed Y. Expected dimension fits since p S≤q d and deleting marks lowers. Larger d actual last embedding extension by independent radial slabs. 
This is legal actual ordinary LOWER bound, not rank defect dimension only and not assuming owner deletion kills arbitrary kernel; we deliberately reduce active count to create proved blockwise independence then remove simple fibers. 

## 5. Use and nonclaims
 
New quantitative true lower rank near critical in extreme interval for arbitrary period, even fixed physical W with D≥M and any aspect satisfying q/S gate. Can serve bounded-defect seed (fixed W) or normalized near-critical lower input for addition/recovery of physical factors, provided separate mixed/upper recovery theorems' exact scope. No proof of exact critical floor, ceiling, arbitrary k growing, arbitrary min small-axis ratio outside interval, or full AOP. Leaves O(W) owner loss (not negligible mathematically when user asks exact). Graph-bank exact full rank coupling still unresolved; this avoids it by honest owner deletion. No Lean/H3 restart.
