# Weighted physical column subsets and forest pivots: consecutive high-q corridor almost to half the minimum width

2027-01-01 JST. Immutable new symbolic capacity proof, independent review requested. Consumes actual high pair quotient and Gale reduction of MATRIX-HIGHQ-HELPER-PACKETS.md SHA e73628ba20bb6962555e14e2582f229932b70a72b79d52c637a5b41211d79c12, literal sparse incidence of SPARSE-HELPER-INCIDENCE.md SHA1534141aedf61c4032e27e51175ea893e6e460f318192a2b43c27e82b97b7832, and the separately exact pair quotient guard of COLLAPSED-NONTESTED-PAIR-TILES.md SHA52385244ecf968db1864a4ad912658c6ca59cb722df96863eb7b050bee0c5e93. The new extra-evaluation argument below is independent of the hierarchical remainder-one candidate, does not need the old fixed disjoint col rectangles, and includes all remainders and all local partial gcd packets. No finite raw tensor rank computation, global AOP or Lean claim.

## 1. Actual scope and exact local packet

For matrix core A×B, G=A+B−2, choose d≥2, q=G−d≥d+1, H=2q+d, n=AB−H. Set k=floor(q/d), u=q mod d, δ=gcd(q,d), g*=q/δ, L*=d/δ. The old true Gale reduction needs any local rectangle of g≤g* disjoint pair groups and L≤L* actual extra owners: compound rank min(dg,qL). If g=0 or L=0 rank zero trivial. In a pair group choose actual labels x,x' in A, actual d second vectors y_l in B. Genuine radial products x y_1, x' y_2, (x+x')y_l for l≥3. Real associated directions D_l=x' y_1, x y_2, x y_l (l≥3), all genuinely in the two projected owner tangents modulo S. In bridge-only rank-open their quotient dimension exactly d by dependency. During evaluation witness these exact group quotient dimensions are NOT assumed.

Use the actual sparse allocation:
- private groups tested exclusively by one extra, at most k per extra;
- if needed h shared groups, with consecutive chunks of ≤u assigned per extra (all length u except possibly the last rowfull partial chunk); one chunk meets at most two adjacent shared groups, no nonadjacent shared group can share an extra. Each direction assigned at most once; all directions assigned except possible final partial shared group. At most h≤u, L_a≤L active chunks. Each shared group has at least two touched extras except possibly final group: full d positions covered by chunks length ≤u<d. A shared group intersects its predecessor's set of touched extras in at most ONE label, intersects all earlier nonadjacent sets trivially. If u=0 no shared groups.
- for each touched extra f in a shared group and each unassigned-to-f direction D_l, retain literal pure radial helper (x_dir+u_f)⊗y_l, where p_f=u_f⊗z_f is that actual extra. No helper for f's untouched groups (Gale coefficient zero there). Thus N_f(D_l)=0 exactly when needed. Total helpers ≤dL by consecutive chunk boundary count of sparse incidence. Assign method provides the exact required number of tested private/shared coords min(dg,qL). Unused groups in columnfull may remain as designated true pair labels but have no tests/helpers; treat as untested private. All special label positions distinct; assume n≥dg+L+dL.

## 2. Genuine physical projection: overlapping group column subsets, all shared groups full

Fix one distinguished extra e. Choose ALL extra first vectors u_f linearly independent in actual A (sufficient A≥L, as obtained below). Choose independent actual 2-dimensional second reserve Z in B, with z_f distinct projective lines there. All group second vectors chosen among one coordinate basis of complement of Z, N=B−2 available columns. Each group uses ANY subset of d distinct such columns, in any order, subsequently specified by weighted assignment. Unlike old tile method, group column subsets may overlap arbitrarily INCLUDING adjacent shared groups. Actual first vectors x_g,x'_g of a group freely variable over full A (not confined to a fixed row block or outside all u_f). For every untested private group, specialize x'_g=x_g; its d radial columns still pure nonzero, coefficients 1,1,2 on the distinct cols, one first row per used physical col. For tested private and for ALL shared groups retain two freely variable first vectors x_g,x'_g. These are actual specialization choices in the same original bridge/helper parameter diagram, not changes to final generic type.

In true quotient by T_e, first space is A/<u_e> of dimension A−1, second B/<z_e>. The L−1 other extra radials project to independent products of independent projected u_f with nonzero z_f mod z_e, all in reserved second dimension. Nothing else in special group/helper/test list uses that reserved col. Hence independent of all group/helper/test columns regardless of their actual first vectors.

At any specific nonreserve physical column y, each group using it has precisely one original group radial row vector R (one of x,x',x+x') and possibly its genuine direction D (one of x',x), in quotient first space. In a full group these are invertible linear functions of x,x'. In collapsed untested private group R is a nonzero scalar times freely variable x. Tested private group needs R,D; untested private needs R only.

A shared group touched by e has at every direction either desired D test or own-e helper which projects EXACTLY to D. Use this D pivot. All other helpers project to D+bar u_f; subtract D to leave actual residual vectors bar u_f. A shared group NOT touched by e has all helpers targeted at f≠e. If any helpers present, choose one (D+bar u_f0) as pivot and subtract it from others, leaving bar u_f−bar u_f0. If no helpers, only R needed. Distinct groups can use the same physical y. We handle all these residual vectors together before group row vectors; no asserted independent reserved coordinate rows.

Represent residual nominal coefficient vectors as edges in the L-label graph: bar u_f is edge e_f−e_e modulo e_e, contrasts edges e_f−e_f0. For a touched group its star is contained in actual touched label set including e; for an untouched group its star is within its actual helper labels. Each individual group is a forest star (distinct leaf labels). At a fixed physical col, order groups by the original shared group order (arbitrary subset can use y). Each next group's touched label set intersects union of preceding groups in at most one label (only preceding neighbor possibly shares one label). Thus union of stars also forest, regardless of whether adjacent groups occupy same physical col. Edge difference coefficient vectors independent in C^L, e.g. by successive leaf elimination; they have total coefficient sum0, so independent modulo e_e. As actual u_f independent, their actual projected vectors independent. This proves all residual helper contrast rank jointly at that column; no abstract adjustable entries.

IMPORTANT affine pivots. Fix u_f and the contrast vectors at a specific y. For each full group the pair of its original R and retained (D or D+fixed bar u_f0) pivot is an invertible AFFINE map of its two freely variable original row variables modulo u_e (because R,D are invertible linear transforms). When no pivot needed use only R, surjective onto one row. Collapsed private R likewise surjective. Thus the tuple of these selected pivot vectors ranges freely, independently across the different groups USING THAT COLUMN, even if D+u shifts lie in any spans. If total number of such pivots plus independent contrast vectors is ≤A−1, a nonempty rank-open of actual group first-factor variables gives independence at y. For another physical y the *same* group's x,x' may occur, but each condition is a nonempty open in the SAME irreducible actual group-row-variable product: finite intersection, not choosing independent group rows per column. This precisely avoids false independence of unshifted generic rows with shifted D+u pivots. Actual coordinate second labels already fixed by group subsets. Generic nonzero original group labels also in the intersection. Each column is a separate physical coordinate space; hence all special projected radial labels and chosen tests independent, once column count fits. 

## 3. Exact per-group weights and actual integer column assignment

For a shared group j let m_j be count of touched extras. Each group touches at least 2 except possibly final partial (one label). Put weight
   w_j = max(2,m_j) + c_j,
where c_j=1 if m_j≥2 and (group touched by e OR possible final partially unassigned group not touched by e), zero otherwise. At most three groups get +1 (e touches ≤2; one final partial). This is an upper bound for number of vectors of this group at EVERY one of its d physical cols:
- m_j≥2 and e not touched, assigned dir: m_j−1 helpers, one D+u pivot, other m_j−2 contrasts; 1 R +1 pivot +m_j−2=m_j. Unassigned dir in final group: m_j helpers -> m_j+1.
- m_j≥2 and e touched: 1 R+1 true D pivot+at most m_j−1 other helpers gives ≤m_j+1.
- m_j=1: at most one D pivot/helper plus R, no contrasts.
All counts include actual test rows when chosen. If an actual weight bound includes unused pivot slot it is only a capacity overestimate, not additional mark.

By contiguous chunk partition, total incidences Σm_j ≤L_a+h−1 (when h>0). At most one group with m_j=1 contributes 1 extra in max(2,m_j), and at most3 corrections. Hence
   Σ_shared w_j ≤ L+h+3,
   max_shared w_j ≤ ceil(d/u)+2 (u>0),
since an interval of d positions meets at most ceil(d/u)+1 consecutive chunks. With no shared group, sum zero. Tested private weight2, other private weight1. If k_e≤k tested private, g−h−k_e other private groups, the heavy collection (shared plus tested private) has
   W_h≤ L+h+3+2k_e,
   W_total≤g+L+k_e+3.
All g groups use d distinct physical cols. Need a weighted load assignment so at each of the N nonreserve cols sum of group weights ≤A−1. No constraint on intersection between group col subsets, by §2.

Here is a sufficient constructive assignment lemma. Choose heavy (>1; in particular all shared and tested private) groups successively, giving their d columns among d currently least-loaded distinct cols, adding their fixed integer weight there. The difference between max/min load remains ≤maximum weight used: ordering before a step, two both-selected or both-unselected differences unchanged, selected-before≤unselected-before so new cross difference ≤max(old spread,new weight). Hence after all heavy groups max load ≤d W_h/N + max heavy weight (or zero if none). Suppose this ≤A−1. Give each col residual integer capacity C_y=A−1−heavy load.

Let n1=g−h−k_e be number of actual unit-weight groups. For the combinatorial assignment ONLY, pad their number to n1'=max(n1,A−1) using dummy unit jobs. These are NOT actual radial labels, test directions, groups, or marks. If
   d(W_h+n1') ≤ N(A−1),
then Σ C_y ≥ d n1', and 0≤C_y≤A−1≤n1'. For every J∈[0,n1'], Σ_y min(C_y,J)≥(J/n1')Σ C_y≥dJ. These are precisely Hall capacity inequalities for complete bipartite assignment of n1' jobs, each d distinct cols, edges capacity1, col total capacity C_y: in an integral max-flow/min-cut formulation each subset of J job nodes requires dJ and each col can accept min(C_y,J). Hence all jobs assigned. Delete dummy jobs, keeping actual unit groups. Every actual group then has d distinct cols and all column loads ≤A−1. This is a purely exact integer existence proof, not a finite tensor search or artificial owner.

After §2 actual special labels/tests independent, append freely generic remaining actual pure core marks up to n labels, retaining tests (dimension n−1+q after T_e quotient, tested ≤q). Pure projected products span quotient, so successive extension possible. For each e this witnesses a nonempty open in original helper diagram; different column assignments/row collapse choices for different e are only independent witnesses of nonemptiness of opens on same unrestricted physical group/extra variables. Intersect finite all e, obtain original sparse masked compound rank min(dg,qL). Every unwanted touched eval zero by exact original pure helper identity, not just a limit. Release helper formulas with group literal bridge formulas retained, intersect actual group quotient-basis opens, then release to generic unrestricted pure core labels using true pivots. Actual global gcd packets and Gale reduction of dependency apply without any change.

## 4. Explicit shape-uniform consecutive corridor, all remainder u

Sorted b≥a≥150, orient actual rows A=b, cols B=a. Set D=floor((a−16)/2). For every d with 2≤d≤D, q=a+b−2−d≥d+1, H=G+q. Earlier collapsed-tile result covers d≤floor((a−12)/3); for the remaining d we have d>(a−12)/3≥a/4 (a≥48). No need that earlier source's reserve compression for new d.

Local g≤g*≤q, L≤L*≤d, h≤u<d, k=floor(q/d)≤(a+b)/d≤4(a+b)/a≤8b/a. Physical N=a−2≥d, 2 reserve cols; A=b≥L. d/N≤1/2 since d≤(a−16)/2.

Heavy max:
- if u=0 (or no shared groups), only weight2 jobs, d W_h/N +2 ≤k+2≤b−1, empty heavier collection trivial;
- if u>0, by §3 at most
   (d+u+3+2k)/2 + ceil(d/u)+2
   ≤ d/2 + u/2 + d/u + k + 9/2
   ≤ 3d/2 + k +5.
The last inequality uses convexity of u/2+d/u on [1,d−1], maximum at endpoint; at1 equals d+1/2, and at d−1 equals (d−1)/2+d/(d−1)≤d+1/2 for d≥2. This bound≤3a/4+8b/a+5≤(3/4+8/150)b+5≤b−1 for b≥150. If u>0 but shared absent same bound safe.

Padded total:
   W_h+n1' = max(W_total, W_h+b−1)
   ≤ max(g+L+k+3, b−1+L+h+3+2k)
   ≤ max(a+b+k+1, b+2d+2+2k)
   ≤ a+b+2+2k ≤2b+2+16b/a.
Consequently
   d(W_h+n1') ≤ (a−16)/2*(2b+2+16b/a)
      ≤ ab−16b+a+8b ≤ ab−7b < (a−2)(b−1),
because a≤b. Thus exact assignment lemma always works, all partial packet cases and all u. All integers in required Hall inequalities are literal; no real-to-integer rounding assumption.

Independent exact pair-basis guard: (A−2) floor((B−2)/d)≥2b−4≥q−1 (q≤2b−2−d,d≥2); own full 2×d pair and other one-row collapsed strips in quotient as in prior accepted group proof. Label bound n≥ab−4b and required dg+L+dL≤dq+d+d²=d(G+1)≤(a−16)b=ab−16b. All true actual selected owner/bridge/helper radial marks available with no coincidences-in-label-count. Generic StrongQFrame holds q≤G−2, q≥3, min≥150 via accepted skew base. No shape inference without those actual prerequisites.

Therefore for EVERY consecutive n_d=ab−2G+d, 2≤d≤D=floor((a−16)/2), actual expected generic marked rank min(abc,c n_d+tG) for all c≥1 and all t+w=n_d with only third-direction auxiliary count w. At t=n_d these are true ordinary ranks. Thus all ordinary ranks exact expected for every integer third c in
  ceil((ab−2G+2)G/(2G−2)) ≤ c ≤ floor((ab−2G+D)G/(2G−D)).
Both literal critical floor and ceil lie in consecutive proved counts; deletion/appending yields all ranks. At square a=b the new index range approaches a/2 minus fixed constant, with NO congruence condition (all u). This is a substantial consecutive enlargement beyond earlier ~a/3 index corridor, not full gap to near-unbalanced or all arbitrary formats, not Lean. Independent audit requested specifically overlapping physical columns and affine pivot surjectivity, forest acyclicity even adjacent groups, exact heavy load/temporary unit Hall jobs, and all arithmetic/actual mark counts.
