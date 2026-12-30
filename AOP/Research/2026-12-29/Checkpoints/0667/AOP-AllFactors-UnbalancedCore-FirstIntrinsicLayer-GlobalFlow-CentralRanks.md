# First intrinsic layer beyond c_safe: actual global integer routing and central critical ranks

Status: new mathematical proof candidate for independent audit. Uses root independently passed partial theorem AOP-AllFactors-UnbalancedCore-FirstIntrinsicLayer-CurveMatrix-And-TargetRank.md: true intrinsic relation matrix, actual sparse-driver target rank and coordinate packing, with explicit driver caps. This addendum proves a feasible global routing and therefore genuine expected rank for each adjacent critical p in the FIRST intrinsic layer k=B0 whose actual grouped excess κ≤h and j≥2, both signs. Also some κ>h upper and j1 gates. It does NOT claim every format in the whole first layer has both adjacent ranks covered; lower κ>h extra incoming-radial kernels remain. No universal AOP or Lean.

## 1. True first-layer core and actual grouped deficits

Let vector dims 40≤d≤a≤b≤c, a≥162, matrix core M=ab,A=a+b−2,B0=M−A. First intrinsic layer selected d uses
 t=A+d−1, x=Mc/(c+t) with B0<x<B0+1, k=B0,h=B0+1.
Equivalently c_safe=B0 t/A < c < h t/(A−1). At these c≥h, actual original core (a,b,c) unbalanced. For integer adjacent critical p=dk+j,1≤j≤d−1 let l=d−j, L=c+A−1, S=L+1=c+A, e=N−p−kL, κ=L−e, N=Mc. Literal e∈[0,L] as earlier adjacency. Remainder zero adjacent p=dk or dh separately: k=B0 true own tangent independent, but h intrinsic defective so an adjacent multiple dh not asserted here.

The true unbalanced rank law (Checkpoints/0186 Git932564097108830fa68e9fd28101620fb9a7ace1, audit0187 be1d4c3abd06f836e4a4b5760c8609b44fa6c182) gives original k tangent independence, h rank hS−h (h intrinsic dependencies). Each group pure AB pair tuple generic, actual C vectors independent since c≥h. True quotient by own core tangents is U⊗V with dimensions u=M−r (A or A−1), v=c−r for own count r=k/h, as passed partial theorem. Actual incoming simple labels from other groups project independently generic pure product tensors (actual AB projected pure span U, C projected span V) until capacity, conditionally on the tested group's true own data. Simultaneous separates via original irreducible generic parameter. Thus:
- each low grouped slice true deficit e, independent full original columns;
- each high grouped slice true deficit f=max(h−κ,0), with h genuine independent intrinsic kernel directions as passed and κ−h additional incoming-radial kernel directions if κ>h.
Proof: formal high columns N+κ, intrinsic actual loss h, then add true simple radials until fill. Total grouped actual rank dN−Dtot where Dtot=l e+j f. When κ≤h, expected extra rank target is min(jh,Dtot); since p(L+d)−grouped= jκ+jf=jh. When κ>h, high full, expected extra rank min(jκ,l e) with jh intrinsic available.

A priori e=0 or κ=0 requires same true counts (unlike pure independent h cases); the routing below handles applicable zero-capacity target demands as well. No expected-rank assumption for original high h.

## 2. Exact universal first-layer bounds for packed target criterion

A0≥322 and k=M−A0≥(1−2/162)M>.987M, h>k. Since x<h,
 c < h t/(A0−1) ≤ (3/2)·A0/(A0−1)·M <1.505M
as t=A0+d−1≤(3/2)A0, d≤a≤b. Thus L=c+A0−1<1.52M. The lower c>c_safe=k(1+(d−1)/A0) ensures c>h, indeed k(d−1)/A0≫1. Define common driver cap Ccap=h−A0=M−2A0+1≥.975M. Then e≤L<2 Ccap, f≤h≤2 Ccap, and h≥2 A0. Target-specific actual u is A0 (low) or A0−1 (high), so source arc capacity Ccap≤h−u satisfies sparse-driver disjoint label condition.

For any target assigned E≤its actual deficit (e or f), trivial packing total m+E≤u v by actual quotient dimension m incoming, deficit u v−m. Also E≤v floor(u/2) holds with wide strict margin:
 v=c−r≥c−h>k(d−1)/A0−1,
 floor(u/2)≥(A0−2)/2.
Their product > k(d−1)(A0−2)/(2A0)−(A0−2)/2 ≥ 2k > max(L,h)
for d≥40,A0≥322 and k>.987M (in fact first coefficient >19). Thus the exact actual target coordinate packing with disjoint-driver determinant in the passed theorem applies to ANY routed number ≤target deficit subject only to cap Ccap per source-target. All targeted groups have actual incoming m≤uv (nonnegative actual deficit); nontarget full groups need no extra rank.

If j≤2, literal adjacent remainder gives e < (j+1)L/d+1 ≤3 L/40+1<Ccap, and f≤e because L≥h (c>h and A0≥2). Thus for j=1,2 the common driver cap is not restrictive compared to any single target capacity, useful below.

## 3. Integral max-flow for central κ≤h, j≥2

Set f=h−κ≥0. Each of j high sources owns h independent actual intrinsic relations as passed. Targets: l low groups each demand/capacity e and j high groups each f (deficient if f>0). Complete allowed source→target graph except self high, arc capacity integer Ccap. Need integral flow of size min(jh,Dtot), Dtot=l e+j f. Then choose disjoint actual intrinsic index sets of indicated arc sizes from each source h labels, and per-target sparse drivers as passed. No source targets itself.

For j≥3, verify max-flow cut capacities explicitly. To saturate all SOURCES when jh≤Dtot (lower sign), for any subset of s active source nodes, maximum total reachable target capacity is
 Σ_lows min(e,s Ccap)+Σ_highs min(f,(s−1 if high in subset else s) Ccap).
This is standard cut criterion with arc capacities; show ≥s h:
- s≥3: each low gets ≥2 arcs and each high ≥2, so demands e≤2Ccap and f≤h≤2Ccap not truncated; entire Dtot≥j h≥s h.
- s=2: low no truncation, highs in subset at most lose f−Ccap≤A0 each; effective total ≥Dtot−2A0≥3h−2A0≥2h.
- s=1: its own high target inaccessible, all others cap Ccap. Each other target demand≤2Ccap, so min(demand,Ccap)≥demand/2; sum ≥(Dtot−f)/2≥(j−1)h/2≥h.
Thus all sources saturate.

To saturate all TARGETS when Dtot≤jh (upper sign), use dual cut criterion. For a target subset of size≥3, every source connected to ≥2 of them (only own high forbidden), hence each effective supply min(h,arc sum) =h; jh≥full demands. For size2:
- two distinct high targets, effective supply at least (j−2)h+2Ccap ≥2h≥joint demand;
- one high, one low, effective supply at least (j−1)h+Ccap ≥2h+Ccap≥h+2Ccap≥joint demand;
- both lows, all j supplies h, enough Dtot.
For size1: low demand e≤2Ccap≤j Ccap, high f≤h≤(j−1)Ccap. Thus all targets saturate. Integer capacities/demands give integral feasible flow by augmenting path/max-flow integrality. Perfect satisfies both.

For j=2, e<Ccap and f<Ccap by §2, so arc cap can be ignored (individual target capacity already lower). For lower, each single source reaches Dtot−f≥2h−f≥h; both reach total. For upper, a single high target reachable from one other source supply h≥f, low reachable from both. Any subset of at least two distinct targets is accessible collectively to BOTH sources (each source excludes at most its own high), hence joint supply 2h≥Dtot. This proves the bipartite cut conditions with untruncated target demands. All integer feasible as above.

Thus when κ≤h and j≥2, both signs including perfect have exact global intrinsic flow of required size. No unproved generic coupling.

## 4. Actual simultaneous rank and physical motion

Given the integral flow, choose separately per high source disjoint actual intrinsic owner indices of the prescribed routed counts (sum≤h). For each target, driver capacity condition |I_H,T|≤Ccap≤h−u. By independently passed target-rank theorem, using actual AB generic data and true curve derivative disjoint Γ minors, a legitimate C-quotient coordinate specialization with the packing §2, and a nonzero wedge monomial in target-specific driver weights proves simultaneous independence of all original incoming simple radials and designated intrinsic movements in that target's real quotient. For every actual target separately this proves nonempty open in the SAME original owner data with independent scalar weight coordinates per ordered source→target. Intersect finitely many opens with original true grouped rank opens (including source independent C vectors needed for genuine intrinsic relations). No assumption of mutually freely chosen target quotients.

Chosen-axis physical movement of each high owner j is a single vector whose other coordinate components are the selected target-specific sparse driver weights. Use genuine tangent bases with fixed d radial copies and nonradial core derivatives times varying chosen-axis vector. Each assigned intrinsic relation in source has first-order image into all targeted/unintended target quotients; the target-rank theorem guarantees independence of its assigned columns, BUT one must also ensure the global rank when the same source relation moves into more than one target due shared weights. This concern is addressed by the following literal determinant argument.

For a fixed target T, its sparse drivers are chosen disjoint from selected index I_H,T. The determinant monomial argument for its assigned columns picks a monomial in the weights for that target and the chosen drivers separately per coordinate bin. However other selected source indices assigned different targets may also project nontrivially into T. We need a simultaneous full selected kernel→target rank witness rather than marginal. Introduce independent scalar variables for source-target driver blocks, but note that all rows in one target share these variables. A block determinant whose columns are globally routed may include cross-target assignments with the same total target-wise weight degree. Thus the mere separate target-rank open theorem does not itself guarantee no cancellation. **The global flow theorem above is a routing theorem; completing actual global rank requires a further block determinant or triangular specialization controlling these cross-target terms.** We have not justified that step in this source. The target-rank partial theorem genuinely proves local assigned rank only; do not count routing as full adjacent proof before this joint transfer gap is closed. All previous graph/cube proofs avoided this by exact private edge velocity isolation; shared intrinsic owner weight differences do NOT automatically isolate arbitrary relations.

This section records the exact still-open joint issue, rather than treating independent marginal target blocks as global rank. It leaves a concrete possible route: use different actual driver support subsets and global coefficient combinatorics across coordinate C data, or create target-specific zeroes for unassigned relation components. Need distinguish generic projected block independence from full global minor.

## 5. Other feasible routing cases (also require global actual rank)

If κ>h (high grouped slices full), upper expected increase l e if l e≤j h, with no deficient high targets. For j≥2, each low arc cap Ccap, e≤2Ccap≤j Ccap. Single-target cut holds; any set of ≥2 lows gives each source effective supply h (2Ccap≥h), so total jh enough l e. Thus integral feasible intrinsic allocation (still joint transfer issue from §4). If κ>h lower, required jκ>jh, so intrinsic alone cannot close; extra actual nonintrinsic relations needed. If upper l e>jh, same insufficiency.

For j=1 there is no own-high target arc. In central κ≤h, total expected add B=min(h,l e+f) can be routed to lows iff B≤l e; low arcs e<Ccap by §2. In κ>h upper intrinsic routing iff l e≤h. Again no joint-rank claim. No claim every adjacent critical remainder satisfies even these routing gates. This is an exact allocation step plus isolated open global coupling, not full first-layer proof or universal AOP.