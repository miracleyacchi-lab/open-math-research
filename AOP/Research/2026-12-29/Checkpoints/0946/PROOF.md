# Ordinary A=4 rectangle families C=B+c with arbitrary c≥4: exact adjacent ranks via real cluster transfer and explicit slot graph

Paper-level result: for every integer c≥4 there are explicit unbounded arithmetic progressions of B for which ALL ordinary ranks in vector format (4,B,B+c) have expected affine secant-span dimension. Both adjacent ranks actually proved, no H3 assumption. This generalizes the direct paired ordinary method of (4,B,B+3), source 33019885e3b05289ea96df7b383db0d0e7a0bc002a3245ec3495e64fcf8f852a, by larger true cluster relation degeneration and a separate lower-critical independent-probe construction. Existing min4 literature may already cover these ordinary families; no literature novelty or complete AOP claim. Consumes only CP0886 true high-row local exact rank (PROOF SHA256 12cbd4bf3f3389eb0f208bc113b4029f0ea3a9243334bbbcd5661f1c7ea5fd8c) and elementary actual physical linear algebra below. No Lean.

## 1. Precise arithmetic families and both adjacent target ranks

Fix integer s=c−2≥2, C=B+c. Let types E be unordered pairs of distinct colors from a set of c elements (colors 0,…,c−1), T=binom(c,2). An auxiliary positive integer parameter n0 will be chosen sufficiently large, with explicit bounds described in §4. Set N=2s n0.

If s EVEN, choose
    B=s N T + 1 = 2s² n0 T+1.
Then B is odd and B−1 divisible by c(c−1)=2T.

If s ODD, let k be the positive residue in 1,…,c(c−1)−1 satisfying
    s k+1 ≡ 0 (mod c(c−1)).
Exists uniquely because gcd(s,c(c−1))=gcd(s,(s+2)(s+1))=1; k odd by parity. Choose
    B=s N T + s k + 1.
Then B is even and B divisible c(c−1). For this case n0 is also bounded below by a finite explicit signed-incidence construction in §4.

For either case all sufficiently large n0 are allowed; require B≥3s−3, B−s≥2, B≥4 and 2B>(c−3)(c+2), so all subsequent positive dimensions and exact rank formulas apply. Then genuine expected ordinary affine count per tangent is D=4+B+C−2=2B+c+2=2B+s+4, and
    4BC/D=2B+s−s(s+4)/(2B+s+4)
has strictly fractional last subtraction between 0 and1 by 2B>(c−3)(c+2). Exact adjacent ranks therefore
    r_- =2B+s−1,  r_+=2B+s.
We prove actual rank r_- D at lower and 4BC at upper. All other ordinary ranks follow restriction to subsets of an independent lower tangent tuple or extension of full upper tuple, with generic nonzero rank minors. This result concerns precisely listed B progressions, not every B for c≥4; c=3 previous proof handles every B≥4 separately.

## 2. True ordinary multiple-dependence cluster transfer

Split first factor A=A_D⊕A_R, both dimension 2. Donor t>B ordinary labels with actual y_i∈Bspace,z_i∈Cspace, receiver B ordinary labels (later both critical splits). All x_i original distinct donor split vectors, normalize to x_i=(1,ξ_i) chart. On a nonempty generic core open, every B donor y labels independent (choose X as arbitrary projective B-vectors, conditioned on independent true factor parameters) and the t-label Y matrix has kernel H dim h=t−B. Projection H→coordinates of ANY subset of at most h labels is surjective: complement has ≥B labels spanning B, so can solve the dependence for any specified subset coefficients. This is exact actual coordinate rank, not independent arbitrary matrix coefficients.

For each source ordinary l and any c=(c_i)∈H, define λ_il=c_i/(ξ_i−ξ_l) for i≠l. In A_D⊗B we have actual equation
    −c_l e⊗y_l = x_l⊗β_l + Σ_{i≠l} λ_il x_i⊗y_i,
    e=(0,1), β_l=−Σ_{i≠l} λ_il y_i.
First component zero; second Σ λ_il(ξ_i−ξ_l)y_i=Σ_{i≠l}c_i y_i=−c_l y_l. Multiply by same z_l: left actual ordinary A radial, own right term true B tangent, all others genuine C arms. Thus actual raw relation. Let S span all donor and receiver ordinary pure core p_i=y_i⊗z_i; their full true A⊗S fixed under changing split x_i. After quotient by S, the relation lies in actual donor kernel. Move any desired donor ordinary split vectors x_i→x_i+a_i with genuine a_i∈A_R (zero permitted); the actual receiver cokernel image is
    Σ_{i≠l} λ_il [ (a_i−a_l)⊗y_i⊗z_l ],
including correct own B-arm contribution. Full original tangent of every moved label used, no fake C auxiliary inserted.

Partition a selected donor label list into disjoint clusters, each size ≤h+1; unmatched labels may remain alone. In a cluster J assign distinct slopes η_i and common center θ_J; different clusters and unmatched labels have distinct centers. Specialize donor split ξ_i=θ_J+ε η_i, unmatched at own distinct centers. At ε≠0 outside finitely many collisions all x_i actual distinct. For any source l∈J, scale its actual relation's output by ε. Limit at ε→0 is
    Σ_{i∈J\{l}} c_i/(η_i−η_l) [ (a_i−a_l)⊗y_i⊗z_l ],
other contributions vanish (denominators nonzero in limit). By true H coordinate projection surjectivity, for any fixed i∈J\{l} choose dependence c to prescribe that coordinate nonzero and all OTHER cluster coordinates except l zero. At most h prescribed coordinates. Thus each ordered-pair crossed vector
    [ (a_i−a_l)⊗y_i⊗z_l ], i≠l in same cluster
is a nonzero-scalar limit of some actual scaled kernel relation output (take scalar1 by prescribing c_i=η_i−η_l). Its c can be chosen rationally in actual y by solving using any fixed complement B-column basis; at the given generic y tuple simply hold this dependence fixed throughout split-variable degeneration. We are not asserting independently variable coefficients away from limit or modifying any core label.

Consequently if these genuine directed cluster probe vectors have rank J0 in actual receiver quotient Q, the true physical kernel transfer has rank at least J0 for generic distinct x: some minor of scaled relation outputs nonzero at limit, rational and regular near ε=0 after scaling (only same-cluster poles), so not identically zero. This proves nonempty actual receiving rank-open away from coincidence, not donor rank assumption at singular limit. Fix actual local rank charts and frame/cokernel charts; relation maps expressed by rational minors there. Any full local-rank open can be intersected with this nonempty generic rank-open in joint owner/core/control data. Since receiver depends on donor cores but NOT its split vectors, its Q held fixed during rational path. No assertion each specialized coordinate receiver witness has generic donor y kernel; probe condition will be nonempty open, intersect actual frame and true receiver rank BEFORE rational relation operation.

The whole parent reduced column map modulo fixed genuine A⊗S is block triangular [J_D 0; B_move J_R], since actual ordinary reduced core tangent unchanged and only donor split factors moved. Rank gain over sum of true local span ranks is exactly rank(π_Q B_move|ker J_D). Hence the proved lower J0 is actual ordinary rank improvement, whether or not donor local rank ambient. No external aux in original parent. This is the high-order pole mechanism generalized from disjoint pairs; clusters sizes and directed probe counts explicit. 

## 3. Receiver true coordinate scalar model and row-pair rules

Choose actual B receiver ordinary labels at each B basis vector e_r, distinct first B last-factor basis vectors f_r in C, and distinct A_R split lines x'_r. By physical row constraint H_r(z)(x'_r)=0, row conormal lies in fixed annihilator line ell_r⊂A_R^*. At each occupied f_j, every other row r≠j is killed by ordinary B-direction arm x'_j (different split line), and row j itself by its own full A radial. Thus actual no-opposite-aux receiver conormal consists of B scalar linear forms f_r^*(z) on c free C coordinates g_0,…,g_{c−1}; Bc scalar cells, with ell_r pairwise distinct lines (any two independent). This is a genuine coordinate witness, not claimed generic row positions. Each donor ordinary core p_i=y_i⊗z_i contributes its true shared A_R radial constraints H(y_i,z_i)=0 (two scalar equations). Each directed cluster probe contributes scalar H(y_i,z_l)(a_i−a_l)=0. We prove independence or full rank of these actual scalar rows below.

Row-pair group of two basis rows R={r1,r2}: two base donor labels with same y=e_r1+e_r2 and z of distinct occupied colors p,q. Their two actual shared radials kill both scalar variables in each occupied color, since ell_r1,ell_r2 independent. All other c−2=s colors remain for this group. If each label's assigned cluster contains its own color, EXCLUDES the other group occupied color, and has distinct colors across labels, then its directed probes (as y of this base label) give one scalar equation per other cluster color, at that missing coordinate. For both labels together there are at most two equations per missing color. If both target the same color, their control differences are independent provided the two labels' clusters are disjoint: they depend on disjoint freely variable actual control vectors from the two clusters. Choose generic control variables with all required two-direction independence and nonzero evaluations on ell_r for all needed differences; each condition nonempty open, finite intersection in same control product. Thus all those base directed probe restrictions are independent on the group's remaining scalar cells. If both labels' clusters target all missing colors, group killed. If both omit same extra missing color h, its two row scalar values at h remain entirely untouched. Other colors targeted once leave one degree, twice zero; proofs below use these exact rules, not generic evaluation count unsupported by coordinate witness.

## 4. LOWER critical: exact combinatorial construction for independent probes

Split r_-=2B+s−1 as t=B+s−1 donor ordinary and B receiver ordinary. There are no true outside aux, but local donor has B opposite shared A radials, receiver t opposite shared A radials.

Exact donor CP0886 high m=t≥B, rcell=2B−t=B−s+1≥2, q=C−t=3, hcell=2. Its true corank is max(0,3(B−s+1)−2B)=B−3s+3 by B bound. Its raw dimension t(B+C)+2B, so raw minus true rank is exactly
    κ=t(B+C)−2BC+(2B−t)(C−t)=t(t−B)=t(s−1).
Receiver CP0886 equality high with B ordinary and t Aaux has true corank gamma=B c−2t=sB−2(s−1)>0, hence rank equals raw B(B+C)+2t. Thus exact global raw deficit relative to local rank sum is κ, even though donor not necessarily full. Need independent receiving cross images count κ=t(s−1). We construct receiver witness where **all** directed probes from clusters of size s are independent modulo receiver original constraints. Donor h=t−B=s−1, so clusters of size s permitted in §2. 

### Slot graph and genuine base group matching

A full cluster of size s has one label at each allowed color p outside a chosen excluded pair E (s=c−2). Define slot vertex (E,p). Construct compatibility graph G whose vertices are these slot types and whose edge joins (E,p),(F,q) iff p∈F, q∈E. As p∉E,q∉F, the types E,F differ and p≠q. Joining two such slots as the two labels of a row-pair group with occupied colors p,q ensures each label's cluster excludes the group's OTHER occupied color. They necessarily lie in disjoint clusters because excluded types differ. Hence all group rules of §3 apply. Each graph vertex has degree 2s: choose q∈E (2 choices), then pair F must contain p and not q, choose other element from c−2=s possibilities. Graph connected and nonbipartite: for each triple of colors the three slots whose E is the other two form a triangle. Two triples sharing two colors can connect via an edge between respective slots, e.g. for triples {a,b,c} and {a,b,d}, slot ({a,c},b) connects ({b,d},a). Graph of triples connected by successive one-color replacements; thus all vertices connected, triangles give odd cycle.

For even s, create N=2s n0 full clusters of every type E. There are exactly N copies of every slot type. Pair slots with edge multiplicity n0 along EVERY graph edge: vertex demand met exactly by degree2s. Every slot physically used once, each matched edge labels one ROW PAIR. Base label count s N T=B−1 even as specified. Thus B−1 rows assigned in these pairs, last row singleton unused for lower independence (allowed). Add one extra cluster of size s, all s extra labels with allowed colors of any fixed excluded pair. Base+extra count t=(B−1)+s=B+s−1 exact.

For odd s, create N full clusters per type plus k additional full clusters of one chosen type E1 (arbitrary). Add one special cluster of (eventual) size s type E0 with exactly ONE base slot p0∉E0; remaining s−1 slots will be extra labels. Thus required base slot counts are
    N+δ_v at vertex v, δ_v=k if type E1, +1 at special vertex (E0,p0),
sum of δ_v=s k+1 even. We now give actual NONNEGATIVE integer matching of these demands for n0 sufficiently large, not assume unconstrained divisibility.

For any connected graph with odd cycle, integer span of unsigned incidence edge columns e_v+e_w is the lattice of integer vectors of even total sum. To prove, choose root r on an odd cycle. Alternating signed sums of successive edge columns along a path from v to r yield e_v−e_r for even path and e_v+e_r for odd path. Odd cycle alternating sum yields 2e_r. Hence all differences and 2e_r in integer span, and any integer δ of even total expressed as Σ_{v≠r}δ_v(e_v−e_r)+(Σδ_v/2)·2e_r. Conversely all edge columns have even total. Apply to G, get fixed integer signed edge multiplicities η_e with vertex sums δ_v. This is finite explicit from paths/triangle; no numerical or existence-of-rank trick. Choose n0 large enough all n0+η_e nonnegative (and large reserve bound below). Then use actual integer edge multiplicities n0+η_e. Vertex sums 2s n0+δ_v=N+δ_v exactly. Pair copies of slots along these edges; since excluded types unequal, group base labels from genuinely distinct clusters. Total base slots s N T+s k+1=B even, each base slot used once, giving precisely B/2 row groups. Fill remainder of special cluster E0 by s−1 extra labels at its remaining colors, so total donor t=B+s−1 exact. k odd condition assures B even; its congruence assures B divisible c(c−1).

### Independent base probe constraints and reserve unused scalar slots

Assign each matched base-slot edge to a distinct pair of receiver row indices, its two occupied colors from the slots' p,q, both labels' actual y=e_r+e_s, actual z=g_p,g_q. Keep cluster assignments as above. Every base label is in a cluster of size s with distinct colors and omits counterpart occupied color, so actual outgoing directed probes at its y target s−1 DISTINCT missing colors (never occupied). Even when a partner label is extra, its z is still the appropriate slot color. By §3 all base radial constraints (2 each) plus all directed probes with base y (s−1 each) are independent: each group radial covers four scalar entries, and at any remaining color at most two constraints; if two their actual control differences use disjoint clusters and hence independent. They total (number of base labels)(s+1). This independence holds before specifying extra y, since such y never occurs in base-directed probes; the partner's core last coordinate and free displacement suffice.

Need reserve completely untouched row scalar slots. For any color h, choose distinct p,q≠h. Graph has actual edge between slot types ({q,h},p) and ({p,h},q). For a row group of this type, both labels have common omitted extra color h: their clusters target every missing color except h. Thus both rows' scalar variable at h is ENTIRELY untouched by every base radial and base-directed constraint. This remains true even if their cluster includes extra labels, whose colors fixed at their slots. Choose n0 sufficiently large that every edge multiplicity (n0 or n0+η_e) is ≥ceil((s+1)/2). Then for EACH color h there are at least ceil((s+1)/2) such reserve groups, yielding ≥s+1 available unused row variables at color h. Edges for distinct h as above necessarily distinct types (common excluded color h unique), and groups use disjoint rows. A group of this particular reserve type has unused coordinates only at h; no ambiguity across colors.

### Independent constraints from extra ordinary labels using unused row slots

Extra cluster size s, with either s extra labels (even s case) or s−1 extras plus orphan base label (odd s). Each color in this cluster appears once. For extra label whose own color p, choose its true B-vector y to be sum of the following distinct coordinate basis rows, otherwise zero:
- TWO unused reserve rows whose free untouched coordinate is color p;
- ONE unused reserve row for EACH of other s−1 cluster colors q, whose untouched coordinate is q.
Use mutually distinct rows for all allocations of all extra labels. There are enough: for a color p occupied by an extra, required count is two own plus ≤s−1 other-label crossings, at most s+1; for a color not of an extra at most s−1. Reserve ≥s+1 per color as above. This is genuine B vector, not a grouped Segre core freedom beyond the actual single B factor.

After imposing all base constraints, each reserved selected row is free ONLY at its allocated color. At own z=g_p this extra label's true A radial therefore evaluates precisely two previously untouched row variables, with distinct ell lines, rank2. At each other cluster color g_q, the outgoing directed probe from this extra y has precisely one previously untouched row variable, scalar ell_row(a_extra−a_partner) nonzero generically. Thus s−1 additional independent conditions, with disjoint row variables for all extra labels and all these evaluations. Control nonzero evaluations finite nonempty generic opens, simultaneously with prior base-group two-direction independence; no conflicting fixed directions. This proves all 2t radial and t(s−1) directed equations independent on actual receiver's Bc scalar cells. Count combined t(s+1)≤Bc for large B (difference B−s²+1), ensured by the large reserve parameter. Even if some unused singleton row remains, lower needs independence, not full ambient.

Therefore at this genuine coordinate core/receiver/control witness, original receiving span rank exactly 2BC−Bc+2t (equals known true generic), and ALL κ=t(s−1) directed probes from these clusters independent in its quotient. This is an actual augmented-span minor rank-open, no source coefficient genericity required at the coordinate witness. Intersect with true receiver rank chart, generic donor y full-spark and actual local rank charts on the joint physical product, as in §2. The physical cluster degeneration now gives actual transfer rank ≥κ into receiver. Since parent raw is sum of child raw counts and this equals donor raw deficiency (receiver injective), rank parent achieves nominal r_- D (below ambient). Lower critical closed, even when donor actual local corank positive.

## 5. UPPER critical: all receiving cells killed by clusters, both B parities

Split r_+=2B+s as t=B+s donor ordinary, B receiver ordinary. Donor CP0886 m=t>B, rcell=B−s≥2, q=C−t=2, hcell=2, u=B gives saturation 2B≥2(B−s), true donor full2BC. Receiver equality high t_R=B,u=t true corank
    gamma=Bc−2(B+s)=s(B−2)>0.
Need receiving rank gamma. Donor actual y kernel dim h=t−B=s, so clusters of size c−1=s+1 allowed by §2.

### Even B divisible c(c−1)

B/2 is multiple of T=binom(c,2). Choose equally many row groups for each unordered occupied color pair {p,q}. For each group set its two donor base labels as before, y groupe_r+e_s, z=g_p and g_q. For each excluded color q, collect the labels at color p from groups of type {p,q}, all p≠q occur equally many by balanced group counts. Partition these into clusters each exactly one slot of each color other than q, size c−1. Every base label used once; the other label of its row group is in cluster excluding p (distinct). Thus each base label crosses to ALL s missing colors (all colors except its own p and its group's other q). For every group's each missing color, two distinct actual control differences from its two disjoint clusters give independent row evaluations. Base radial+all these actual probes kill all Bc cells. Extra s donor labels (t=B+s) arbitrary actual pure cores, may stay unmatched and unmoved. Any extra radials harmless. This yields actual augmented receiver span full on coordinate witness.

### Odd B with B−1 divisible c(c−1)

Use B−1 regular rows grouped exactly as above with balanced color-pair groups, and singleton row r_* unused by regular groups. There are B−1 base labels and s+1 extra labels. Start regular clusters as even construction. Pick any ordinary row group occupied colors p,q and a distinct missing h. Its mark i of color p is in regular cluster excluding q; its other mark j of color q in cluster excluding p. Put the s+1 extra labels into one new cluster of all colors except h, with each y=e_* (singleton). Swap mark i into this extra cluster with singleton extra label e of color p (same color, so regular cluster excluding q keeps its color pattern and same count). Modify extra label f at color q (present in new cluster excluding h; distinct from swapped p) to z=g_q+g_h instead of g_q; keep y=e_*. All other extra cores unchanged. 

Regular groups except selected one remain valid: their clusters retain partner colors, including replaced i by e of same z=g_p, so directed probes at their y still target every missing color and two independent controls per missing. For selected group occupied p,q, mark j's cluster unchanged and covers all missing. Mark i now in cluster excluding h; its partner colors other than p include every desired missing except h and also q. The modified singleton partner f at z=g_q+g_h contributes at h because group's q already zero by its shared A radial. Hence mark i ALSO supplies exactly one probe at every missing color (including h), completing selected group via independent differences from j's different cluster. Thus ALL regular groups killed.

Singleton extras give own radials at all colors except p? Swapped e retains z=g_p in its new regular cluster, so actual extra label list remains all q'≠h, except label at q now vector g_q+g_h. These span all scalar coordinates except one relation between q,h. In regular cluster excluding q, swapped singleton e has a partner mark at color h with pure z=g_h (h≠p,q). Its directed probe yields nonzero scalar ell_*(a_e−a_partner) f_*^*(g_h)=0. Then singleton q+h radial relation kills q too. All other singleton colors already zero. Combined full actual receiver span.

Control independence conditions remain finite nonempty: for each regular group two labels are in distinct clusters (selected group now clusters excl h and excl p, still distinct), so differences for repeated missing color use disjoint control sets; required scalar nonzero at singleton one independent difference. No physical label is duplicated by swapping; modification changes actual last-factor vector of one singleton extra to actual coordinate sum in C. Coordinate witness can have duplicate core labels, allowed for rank-open full proof. Receiver actual generic rank/open and donor full-spark/rank opens intersect as before.

Thus in both B parities, genuine receiver span+directed cluster probes full, so by §2 true transfer fills actual generic Q of dimension gamma. Donor full plus receiver rank plus gamma gives full parent4BC. Upper critical closed for exactly these arithmetic B progressions. 

## 6. Combined result, limitations

Both adjacent ordinary ranks proved with original ordinary owners only. Lower needs actual donor excess t(s−1) and independent directed probe images; upper needs actual donor full and directed probes spanning Q. Rational degeneration used only to show nonzero leading minor and generic physical rank, not assert local generic rank at collision. The slot-graph and pure coordinate witnesses are in actual B vector factor (single, not grouped Segre), actual C vector factor and actual A motions. Thus no arbitrary independent transfer matrix assumption. For each integer c≥4 this supplies explicit unbounded progressions B with C=B+c and ALL ordinary ranks expected. s3 etc may require large B but finite construction exact; no serial search of tensor formats. Existing min4 work may already prove same shapes, novelty not claimed. For other B or arbitrary minimal dimension need further proof. This work does not modify entire AOP status or Lean.

## 7. Exact finite combinatorial/arithmetic replay

The following independent script constructs actual finite slot graph, signed incidence demands, nonnegative multiplicities, clusters, reserve row group slots, and extra label allocations for sample s=2,3,4,5, checking actual rank-proof combinatorial counts and exact local/parent arithmetic. It performs no numerical tensor ranks; all linear independence arguments are proven above using actual line evaluations and rational coefficient limits. For other cases same deterministic construction symbolic. The earlier B+3 independent physical GF1009 witnesses are not rerun.

```python
#!/usr/bin/env python3
# Exact combinatorial/arith replay for lower and upper ordinary cluster family.
# No tensor ranks inferred from numerical scan; checks finite slot construction symbolically.
from itertools import combinations
from collections import defaultdict,deque,Counter
from math import ceil,comb
def build(s):
 c=s+2; colors=set(range(c)); types=list(combinations(range(c),2))
 V=[(E,p) for E in types for p in sorted(colors-set(E))]
 edges=[(i,j) for i in range(len(V)) for j in range(i+1,len(V))
        if V[i][1] in V[j][0] and V[j][1] in V[i][0]]
 adj=[[] for _ in V]
 for h,(i,j) in enumerate(edges):adj[i].append((j,h));adj[j].append((i,h))
 assert all(len(a)==2*s for a in adj)
 root=0;prev={root:None};qq=deque([root])
 while qq:
  v=qq.popleft()
  for u,h in adj[v]:
   if u not in prev:prev[u]=(v,h);qq.append(u)
 assert len(prev)==len(V)
 E0,p0=V[root];E1=E0
 delta=[0]*len(V);eta=[0]*len(edges)
 if s%2:
  k=next(k for k in range(1,c*(c-1)) if (s*k+1)%(c*(c-1))==0)
  assert k%2==1
  for i,(E,p) in enumerate(V):
   delta[i]=k*int(E==E1)+int(i==root)
  # Add alternating path sums for nonroot demands.
  for v in range(1,len(V)):
   w=v;sign=1
   while w!=root:
    u,h=prev[w];eta[h]+=sign*delta[v];sign=-sign;w=u
  rd=sum(eta[h] for u,h in adj[root]);need=delta[root]-rd
  assert need%2==0
  # A triangle through root (the three slot types on its triple).
  u,v=next((u,v) for u,_ in adj[root] for v,_ in adj[root]
           if u!=v and any(x==v for x,_ in adj[u]))
  eidx=lambda a,b:next(h for x,h in adj[a] if x==b)
  for a,b,sgn in ((root,u,1),(u,v,-1),(v,root,1)):
   eta[eidx(a,b)]+=sgn*(need//2)
 else:k=0
 assert [sum(eta[h] for _,h in a) for a in adj]==delta
 L0=max(ceil((s+1)/2),ceil((s+1)/2)-min(eta))
 # Choose sufficiently large L0 to satisfy all critical arithmetic (automatic here).
 N=2*s*L0
 inv={v:i for i,v in enumerate(V)}
 slots=defaultdict(list);labels=[];clusters=[]
 def cluster(E,mode='base'):
  ids=[]
  for p in sorted(colors-set(E)):
   idx=len(labels);labels.append((E,p,mode=='base' or (mode=='orphan' and p==p0)))
   ids.append(idx)
   if labels[-1][2]:slots[inv[E,p]].append(idx)
  clusters.append(ids)
 for E in types:
  for _ in range(N+(k if E==E1 else 0)):cluster(E)
 cluster(E0,'orphan' if s%2 else 'extra')
 B0=sum(len(v) for v in slots.values())
 B=B0+(1 if s%2==0 else 0);C=B+c;t=B+s-1
 assert len(labels)==t
 assert (B%(c*(c-1))==0 if s%2 else (B-1)%(c*(c-1))==0)
 rowgroup={};groups=[]
 for h,(i,j) in enumerate(edges):
  mult=L0+eta[h]
  assert mult>=ceil((s+1)/2)
  for _ in range(mult):
   a,b=slots[i].pop(),slots[j].pop()
   assert a not in rowgroup and b not in rowgroup
   rowgroup[a]=len(groups);rowgroup[b]=len(groups);groups.append((a,b))
 assert all(not q for q in slots.values()) and len(groups)*2==B0
 label_cluster={i:k for k,g in enumerate(clusters) for i in g}
 reserve=defaultdict(list)
 base_equations=0
 for g,(a,b) in enumerate(groups):
  E,p,_=labels[a];F,q,_=labels[b]
  assert p in F and q in E and p!=q and label_cluster[a]!=label_cluster[b]
  targetsA=[labels[j][1] for j in clusters[label_cluster[a]] if j!=a]
  targetsB=[labels[j][1] for j in clusters[label_cluster[b]] if j!=b]
  assert len(targetsA)==len(targetsB)==s-1
  assert not ({p,q}&(set(targetsA)|set(targetsB)))
  assert max(Counter(targetsA+targetsB).values(),default=0)<=2
  base_equations+=4+len(targetsA)+len(targetsB)
  untouched=colors-{p,q}-set(targetsA)-set(targetsB)
  for h in untouched:
   reserve[h]+=[2*g,2*g+1]
 # A group can have at most one totally untouched color (each label targets s−1 of s missing).
 assert len({r for vals in reserve.values() for r in vals})==sum(map(len,reserve.values()))
 used=set();extra_equations=0
 for i,(E,p,isbase) in enumerate(labels):
  if isbase:continue
  needs=Counter({p:2})
  for j in clusters[label_cluster[i]]:
   if j!=i:needs[labels[j][1]]+=1
  assert sum(needs.values())==s+1
  for h,n in needs.items():
   for _ in range(n):
    r=reserve[h].pop()
    assert r not in used;used.add(r)
  extra_equations+=sum(needs.values())
 assert base_equations+extra_equations==t*(s+1)
 assert t*(s+1)<=B*c
 # True donor/receiver ranks at lower critical.
 ambient=4*B*C;D=2*B+c+2;rlo=2*B+s-1;rhi=rlo+1
 assert rlo*D<ambient<rhi*D
 gammaD=3*(B-s+1)-2*B
 assert gammaD>=0 and B-s+1>=2
 rd=2*B*C-gammaD
 kap=t*(B+C)+2*B-rd
 gammaR=B*c-2*t
 assert kap==t*(s-1)>0 and gammaR>=kap
 rr=2*B*C-gammaR
 assert rd+rr+kap==rlo*D
 # Upper critical donor full, receiver positive gap and raw arithmetic.
 thi=B+s
 assert 2*B>=2*(B-s)
 ghi=B*c-2*thi
 assert ghi==s*(B-2)
 assert thi*(B+C)+2*B+B*(B+C)+2*thi==rhi*D>ambient
 print('s',s,'c',c,'B',B,'C',C,'k',k,'N',N,'edge baseline',L0,
       'base groups',len(groups),'clusters',len(clusters),'extra slots allocated',len(used),
       'lower equations',base_equations+extra_equations,'lower kappa',kap,'upper gap',ghi)
for s in range(2,6):build(s)
print('PASS')
```

Actual Python3 stdin rc=0:
```text
s 2 c 4 B 97 C 101 k 0 N 8 edge baseline 2 base groups 48 clusters 49 extra slots allocated 6 lower equations 294 lower kappa 98 upper gap 190
s 3 c 5 B 4000 C 4005 k 13 N 132 edge baseline 22 base groups 2000 clusters 1334 extra slots allocated 8 lower equations 16008 lower kappa 8004 upper gap 11994
s 4 c 6 B 1441 C 1447 k 0 N 24 edge baseline 3 base groups 720 clusters 361 extra slots allocated 20 lower equations 7220 lower kappa 4332 upper gap 5756
s 5 c 7 B 69426 C 69433 k 25 N 660 edge baseline 66 base groups 34713 clusters 13886 extra slots allocated 24 lower equations 416580 lower kappa 277720 upper gap 347120
PASS
```
