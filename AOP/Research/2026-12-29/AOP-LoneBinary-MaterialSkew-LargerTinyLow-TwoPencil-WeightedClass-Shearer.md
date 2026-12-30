# Larger tiny-low: two-pencil TAG banks, weighted classes remove divisibility

Status: mathematical proof candidate for independent audit. Extends AOP-LoneBinary-MaterialSkew-LargerTinyLow-CollectiveTwoPencil-Tags.md with exact weighted test patterns and SAME-tag-per-class reuse. Removes e|Tκ; original H'-Shearer removes T|H. Scope material skew (2,d,b,c), d→∞,d=o(b),c/b→ρ∈(1,∞), physical last c, actual adjacent mixed κ∼b,e=σ=o(b), assumed
  liminf e/d²>0, e=o(d³).
No extra growth relation b except as stated; all actual proofs pending independent audit of two-pencil underlying source and this extension. Together with o(d²) weighted sparse proof would cover all e=o(d³) (except small tiny-low covered separately). Neither arbitrary e≥d³ nor all AOP claimed.

## 1. Source subset, exact weighted class sizes

Use actual p=r,k,h,H,L,N,S as two-pencil source. H∼ρe,L∼ρb, k,h∼αd, α=2/(1+ρ)<1, κ∼b. Choose T=floor(δ_T d) positive with small fixed δ_T, H'=T floor(H/T), choose ANY H' highs partitioned into T equal types G=H'/T∼e/d. Type source planes selected by all local highs (different type v matrices), others ordinary. Eventually G→∞. Choose m_target=floor(δ_m d), small fixed δ_m with δ_T≪δ_m. Constants sufficiently small depending α,ρ and a positive lower bound on e/d²; choose δ_T δ_m so
  K0 = floor(e/(T m_target)) ≥16
eventually. Also K0=O(e/d²)=o(d). Set w=T K0, m=floor(e/w)∼m_target up to small relative constant from floor K0 (within factor 16/15), q=floor(e/T), r1=e−T q<T, g0=q−K0 m∈[0,K0−1]. Then p0=e/(Tκ)>0 tends zero (e=o(b),T→∞). Define exact integers
  F=floor(m/p0)−1,
  N_M=floor(q/p0)−K0 F,
  κ_S=κ−K0 F−N_M=κ−floor(q/p0)=ceil(r1 κ/e).
F>0 eventual; N_M≥0. Each type has EXACT κ bank cells partitioned into:
 - F FULL classes, each K0 cells per type (total w=T K0 cells of that class).
 - N_M MEDIUM classes, each one cell per type (T total).
 - κ_S SINGLETON cells per type, each its own singleton class (Tκ_S classes total).
Thus a class now may contain several B-coordinate rows within each type's selected pair slot; this is correct because two-pencil rank lemma handles row count K0, unlike sparse rank-per-row. Each class assigned ONE physical source slot, where a high has its one actual selected source pair. 

## 2. Finite weighted test patterns, each exactly e cells

Use three mutually disjoint physical slot sets, one per class family. Full slots M_F=3m (or marginally larger), medium slots M_M≤3(g0+K0+1)=O(K0), singleton slots M_S≤3(r1+T+1)=O(T), omit empty family. Arrange each class family's actual list in a cyclic word of slot indices with spacing at least the largest window length to be selected. General construction: distribute counts as evenly as possible across ≥3 times window-length slot count; concatenate full cycles and remainder. If remainder length ≥window, append first remainder indices; if remainder short append indices in middle band to avoid close wrap duplicates, as in weighted sparse source. If list shorter than slot count just use distinct slots. Full list staggering ensures distinct physical slots in any window length m or m−1. Medium list spacing sufficient for up to g0+K0, singleton up to r1+T. Total M=M_F+M_M+M_S=O(m+K0+T)≤small fixed fraction d (K0=o(d), δ_m,δ_T small), hence can reserve 3D SOURCE +3D TAG per slot, true high source2 +tag3 owners per slot, and ordinary bases outside. All literal conditions 5M≤h,h+M≤d,k+16M<2d,3M≤k can hold strictly.

Construct probability distribution on FULL selections: uniform over all length-m cyclic windows in F list (each marginal m/F). Also partition cyclic list into n_tile=ceil(F/m)+1 disjoint consecutive windows length m or m−1, with exactly n_tile m−F short windows; n_tile≫m, since F~κ/K0 and κ≫e implies F≫d² (because κ/K0≈κ d²/e). Thus feasible. Uniform over tiles gives marginal1/n_tile and expected length F/n_tile. Need E f=p0 F. Because λ=m−p0F∈[p0,2p0), and m−F/n_tile≥m/n_tile∼m²/F≫p0 (m→∞), exact convex combination exists. Hence f=m or m−1, Prob(f=m−1)=λ≥p0, full class marginal p0 EXACT. Full selection finite support F+n_tile.

Conditional on full size f, provisional medium count g=q−K0 f=g0 or g0+K0. Desired avg p0 N_M = q−K0 p0F−ε = E g−ε with ε=q−p0 floor(q/p0)∈[0,p0). Reduce g by ONE on probability mass ε chosen among outcomes g≥1. Availability: if g0≥1 any mass; if g0=0 use f=m−1 branch mass λ≥p0. Split at most one weight interval of full distribution to implement this. Now medium actual count g' equals g or g−1, nonnegative. It fits list N_M: if g0>0, N_M≥g0/p0+K0−1≫g0+K0 (p0=O(d/b),1/p0≫K0 since κ≫e); if g0=0, N_M=floor(K0 λ/p0)≥K0. Choose uniform cyclic windows of medium list of length g' (empty if0) conditional on f and reduction choice. Couple the finite conditional full-window distribution to uniform medium starts via interval overlay (same marginals, at most sum supports). There are at most four (f,reduction) regimes. Thus every medium class marginal E g'/N_M =p0.

Required singleton count s=e−T K0 f−Tg' =r1 if no reduction, r1+T if reduction. If r1=0, κ_S=0 and ε=0 (q/p0=κ integer), no singleton. Otherwise list L_S=Tκ_S≥Tκ/e≫T since e=o(b), so s≤r1+T fits. Choose uniform cyclic singleton windows of that length, couple via interval overlay conditional on these sizes (at most2 regimes). Singleton marginal E s/L_S =p0 exactly because e=T K0 p0F+T p0N_M+p0 Tκ_S. Thus every class, including whichever number cells in it, has inclusion probability exactly p0. Every test pattern selects e literal individual bank cells and at most ONE CLASS per physical slot. Finite support count ≤F+n_tile+1+4N_M+2L_S. Here:
  F≤κ/K0≤b/16+o(b);
  n_tile=O(F/m)=o(b);
  N_M≤K0/p0+2K0=O(κ/m)+o(b)=o(b);
  L_S=Tκ_S≤T²κ/e+T ≤small fixed fraction b (since T=dδ_T and e≥ε0 d², choose δ_T tiny).
Thus support count <b/4 (choose constants conservatively). Give EVERY positive-weight pattern TWO distinct actual original low groups, one first and one second pencil test. Total tested-low groups <b/2<L∼ρb, their owner labels <(α/2+o(1))db. Probabilities are only for averaging rank/dimension, all tested nodes have exactly e actual conormals. 

## 4. Exact physical cells, tags indexed by CLASS not test

Allocate each type t its κ bank cells across distinct dedicated B coordinate columns, different types' pools disjoint as in two-pencil source. For full classes each physical slot gets balanced class count and K0 cells per class, with distinct B columns across that slot's cells. Reuse same B columns across slots within a type. For medium slots similar one cell per class. For singleton type cells can dedicate separate B columns or reuse across singleton slots. Number columns per type O(b/d): full max≤K0 ceil(F/M_F)≤κ/(3m)+K0; medium max≤N_M=O(b/d), singleton max≤κ_S=O(Tκ/e)+1=O(b/d). Hence total dedicated C=O((T/d)b) ≤η b with η sufficiently small via δ_T. B0 complement. All original high relation counts per type exactly κ distinct cells (source slot×B column); no repeated coordinate per type pair. Each col one type and at most one cell per slot, M_s≤total M. Label counts Tκ=O(δ_T db), C d=O((δ_T/δ_m)db) choose δ_T small; actual spare labels plentiful given tested low count above and selected high H'h=o(db) (e=o(b)).

Use same SOURCE 3-space+TAG 3-space true geometry from two-pencil proof for every physical slot. Each type/slot has generic v_t in W0, actual common fixed pair decomposition x± with span D_pool, φ1,φ2 basis W0^⊥∩D_pool^⊥ on source. Generic selected high pair owner m components of v_t, τ_H=φ2/φ1 distinct within type/slot. Actual tag3 owners ensure all rank corrections. At each class C choose TWO distinct nonzero TAG parameters t_{C,1},t_{C,2}, distinct across all classes of the same physical slot. Every cell of this class uses exactly TWO conormal bank forms (as prior source):
  g_{C,s,1}=φ1+t_{C,1} ψ(φ1),
  g_{C,s,2}=(φ2−a_{s} φ1)+t_{C,2} ψ(φ2−a_s φ1).
The source forms φ are of that cell's type/slot; within each class×type row list take distinct a_s, avoid all actual τ_H. Each actual B col G_s collects both forms for each occupied slot cell. THESE TWO ROWS PER CELL ARE FIXED irrespective of how many low patterns select its class. This is the essential correction to avoid tag rank/multiplicity blowup. A class may be selected by many patterns without adding new physical conormal direction per cell.

For a tested low pattern version v∈{1,2}, define its E_l on each physical slot as graph parameter t_{C,v} of its selected class C, or a fresh unused parameter for unselected slot. Let E_l full direct graph of 3D source form space per slot (dim3M). As prior proof, true constant rank of E_l on U (paired source/tag coordinate supports, distinct binary kernel lines), and G_s constant rank2M_s (two source restrictions independent and at most one vanishing coordinate on all A axes, tag/source other side full). Intersection G_s∩E_l is exactly OWN selected row for each selected class cell (matching parameter and version), else zero; for another class/variant parameters different, equation λ(t1−t)φ1+μ(t2−t)(φ2−a φ1)=0 only zero. Thus l's designated conormal span has exactly e rows, EVEN if a cell selected by many other patterns (same two fixed forms). Its actual k owner products in ker E_l with B0 independent feasible; all original radials kill designated forms by their physical constrained types. G_s and E_l eval onto high D_H via true tag3 owners, as before.

## 5. Actual label family and rank witnesses (overlap correction)

Use exactly preceding two-pencil family:
- 2M_s common bank labels at col s; extras n_s=2d−k−4M_s≥0 pure ker G_s at that col;
- 2Tκ−e universal actual mixer labels projected pure in U×A_aux (kills all active forms), B freely entire; low witness places one per unselected conormal ROW, hence 2M_s−z_l,s at col, true independent count;
- 3M_s FLEX per col pure ker G_s and B∈B0⊕Cb_s;
- H' chosen highs source and tag selected owner matrices and ordinary high owners with B0; all actual tested low owner labels pure ker E_l×B0; all remaining ordinary labels unrestricted projected U,A and B0.
All label counts ≤O(d C+Tκ) = small fixed fraction db by δ_T≪δ_m and C bound, tested low count <b/2 with k∼αd, selected high H'h=O(ed)=o(db), actual p∼ρα db. Choose constants small enough to leave strict label reservoir.

True high complement proof identical: type own keep1/omit1 per bank cell projected nonzero, other type keep2 generic transverse, tag block separate. Fill dedicated quotient using extras and FLEX (own deficit3M_s−1, other2M_s−1), all universal mixers placed outside. Other chosen high radials at balanced B coordinates outside tested own axes and palettes, cap per-col load O(ed/b+1)=o(d), at most one active matrix per source/tag block in each B col, ordinary A_aux independent mod fixed H, as earlier. Actual B owner distinct within group. High D_H eval all G,E onto via tag coordinates, so remaining FLEX/other tested low radials projected full B0 quotient; universal mixers outside span2(d−6M)b0−inner tangent−preceding≫2Tκ−e chosen δ_T small. Free radials exact complete. True κ relation basis common sums (one per cell own type), independent actual labels.

True low rank same dedicated count: W_low k actual pure ker E_l, independent A/B/binary, at each col G_s eval rank2M_s−z, common 2M_s independent mod W, universal mixers 2M_s−z independent from W+bank because span dim2(d−6M)>k+4M by strict k+16M<2d, extras fill kernel. Total col rank2d−z, sum2dC−e. Other actual chosen high owner radials in B0 choose balanced per-coordinate cap O(ed/b)=o(d), exclude tested B owners, distinct per active slot and ordinary independent A_aux; W_low pure span≥2d−3M allows generic avoidance of all fixed spans per col simultaneously, as earlier. Restricted FLEX where z>0 at most3M e=O(ed)=o(db), add first from their available raw inner span. 

IMPORTANT difference: different tested lows can share selected class/variant (or same graph parameter), so E_l∩E_l' need not be0. Do NOT assume W_low eval E_l' onto. Instead add all other tested low owner labels by crude dimension Hall margin as prior weighted sparse proof. For every such allowed pure ker E_l' ×B0, its linear span projected modulo tested inner T0 has dimension at least
  (2d−3M)b0−k(d+b0)
    =(2d−k−3M)b0−kd.
With small M/d and C/b=η, this is Θ(db), specifically > (α/2+strict margin)db after choosing δ's small. Number other tested low labels <(α/2+o(1))db and already selected other high radials/FLEX restricted O(ed)=o(db). Thus every other tested low family's available span dimension exceeds entire count of preceding additions, can choose actual independent successively. Their individual true basis conditions open. Nonrestricted FLEX z=0 have W_low eval G_s onto (known), project full quotient, and ordinary free B0 marks fill exact final rank kS+p=N−e. If additional restricted FLEX already counted all with z>0, fine. Genuine rank independence and actual conormal e list exact. All these nonempty opens intersect across selected highs and all tested lows on one broader product; no fake tag-space independence.

## 6. Actual paired class rank bounds and uniform averaging

At this true local witness, each class with type rows yields matrices X and row-weighted X' as prior two-pencil source:
- For actual type t in full class, its K0 rows corresponding to the same source pair slot within that class; medium/single nrow=1.
- φ1 and φ2 same per type/slot, true ratio τ_H distinct, row a_s distinct within class/type, physical source first-owner motion scalar same across its rows. First/second CLASS tag terms are irrelevant to source-only relation components (tag owner motion zero effect on bank sums). After column scaling first matrix X, second X'_{s,H}=(τ_H−a_s)X_{s,H}. 
- Its true rank in a test selecting class C is independent of OTHER classes of that test, since each chosen class at a DIFFERENT physical slot and type velocity groups separate. Each class variant uses SAME graph/tag row forms across all patterns selecting it, so ranks (r_{C,t}^{(1)},r_{C,t}^{(2)}) well-defined in this geometric witness. If singleton absent type no block. 
- True high κ relation cells partition into these class×type matrix blocks; no repeated coordinates, overlapping test choices only reselect complete classes.

For any X product of selected H' high kernel relation components, if combined eval rank≤r at every one of tested low patterns both variants, then for each variant v and pattern P,
  Σ_{C∈P} Σ_t r_{C,t}^{(v)} ≤ r.
Exact average with weights Section3 and uniform class marginals p0 yields
  p0 Σ_C Σ_t r_{C,t}^{(v)} ≤ r.
By two-pencil dimension lemma each block shape rows≤K0, G columns, G/K0²∼d³/e→∞, its simultaneous rank-bound stratum dimension≤G avg(r1,r2). Sum disjoint class/type blocks and finite rank strata:
  dim X bad cone ≤ G Σ_{C,t}(r^{(1)}+r^{(2)})/2 ≤ G r/p0 = H'κ r/e.
Actual joint intrinsic rank condition on all tested lows and chosen high components; this dimension is exact no rounding or divisibility. Projective semicontinuity and genuine high/low rank witness lift intrinsic bound to unrestricted tuple. For every H'-subset of H actual highs choose such a test, finite nonempty open intersections. At global generic maximal transfer defective, combined whole evaluation ranks at each low same r≤e−1, so selected subsets rank ≤r. Algebraic Shearer gives full kernel-image dimension≤Hκ r/e. True global derivative image rank≥u+L r as prior; strict contradiction both signs. Actual first-order original tangent full expected rank. 

This completes stated arithmetic and larger scale gate conditional on independent audit of actual two-pencil kernel lemma and rank products. In particular exact e|Tκ removed: all actual weights and test-row sets literal, probability weights used ONLY rank averaging of real finitely many tested nodes. No AOP complete or Lean claim.