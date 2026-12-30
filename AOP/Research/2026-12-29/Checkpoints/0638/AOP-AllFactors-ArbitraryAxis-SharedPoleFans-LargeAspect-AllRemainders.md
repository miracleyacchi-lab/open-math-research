# Arbitrary shared-pole fans with actual flatten-rank elimination: broader four-factor aspect

Status: mathematical proof candidate for independent audit. Builds on independently accepted actual cube conormal/curve lemmas, cyclic routing, longer-aspect ordinary rank elimination, and shared-endpoint pairs (external five/six and own midpoint four rank), all root PASS. Exact prior filenames:
- AOP-AllFactors-TernarySelectedAxis-OneHighTwoLow-CrossCube-ActualTransfer.md
- AOP-AllFactors-ArbitrarySelectedAxis-CyclicCrossCube-ActualAllRemainders.md
- AOP-AllFactors-ArbitrarySelectedAxis-LongerAspect-LowMidpointRouting-Addendum.md
- AOP-AllFactors-ArbitraryAxis-SharedEndpointPairs-FullHalfAspect-AllRemainders.md
This generalizes one common high endpoint to a genuine fan and handles growing fan sizes by removing small flatten rank *using actual ordinary incoming pure radials*, not generic higher matrices. Two explicit all-rank scopes: (I) 5≤d≤a≤b≤c≤3ab/4, a≥162; (II) 40≤d≤a≤b≤c≤ab/(1+12/d), a≥162, which approaches ab as chosen smallest dimension d grows. No claim all formats/aspects/orders or Lean. For d=3/4 retain prior all half aspect, and the exact individual fan gate below where satisfied.

## 1. Actual fan parameter and incidence extension

In the actual three-core product Y=P(A)×P(B)×P(C) let a fan of size r consist of one common high endpoint p, r independently free private high endpoints q_i, and r true actual midpoints z_i=Γ_i(1) in their separate product diagonal curves Γ_i(t)=⊗_{v=1}^3(p_v+tβ_{i,v}q_{i,v}). The β_i are independent nonzero slope tuples. The fan is a genuine irreducible actual parameter family, p,q_1,...,q_r marginal jointly generic, each z_i marginal generic. Conditional on one own z_j, its own branch is the actual relative family through z_j; the other branches remain independent conditional on their common p. Each z_i decomposes in two opposite cube tangent stars as M_i+(z_i−M_i), the first component in T_p, second in private T_{q_i}. Distinct fans are independent and use disjoint physical labels.

Fix a positive bound s≥r. Let U be a current span whose nonzero conormals F are irreducible trilinear forms and satisfy
  rank_A(flatten F)+rank_B(flatten F)+rank_C(flatten F) ≥ s+2.
This guarantees that a common endpoint p lying in all three flatten kernels costs codim≥s+2 in the product, or is impossible if a kernel empty. For s≤4 it is automatic: every irreducible F has each flatten rank≥2. We derive an actual way to obtain this for larger s in §4.

The fixed-F conditional branch incidence is exactly the passed shared-pair lemma §2. For fixed p∈Z={F=0}:
- all three active partials at p: targeted branch (F vanishes on the whole actual curve, equivalently p,q,z,M) costs ≥3, nontarget (p,q,z) costs ≥2 in its q,β parameters;
- p not all flatten kernels, possibly missing derivatives: either branch costs ≥2;
- p all flatten kernels: either costs ≥1 (endpoint q∈Z).
The p∈Z condition costs ≥1; missing any partial is absolute codim≥2. These facts are prior independently passed, from coprime A,B or the both-identically-zero strata, and apply unchanged to each independent branch.

External fan, no owned midpoint, at most ONE target: desired 2r+1 physical radial columns (common p once and r private q,z pairs), plus a single target M if applicable. Choose a conormal subsystem of dimension the desired count. For each fixed F in it, conditional branch parameters independent given p. In all-active p stratum, total codim ≥1+2r (no target), or 1+3+2(r−1)=2r+2 (one target). In missing-partial but not all-kernel stratum, total ≥2+2r; in all-kernel stratum ≥s+2+r≥2r+2. Projective incidence over the chosen conormal subsystem of dimension one smaller than the desired count proves generic actual independence. This extends passed external shared-pair 5/6 to arbitrary r≤s, still at most one target per tested group.

Own midpoint fan: tested group owns exactly one z_j, receives no target transfer. Desired 2r incoming radial columns (p and all q_i, plus other r−1 midpoints). Require on U true Q-zero elimination at this actual owned midpoint and nonzero coprime Q_F,C_F, as passed. Conditional fixed z_j, specialize its branch p=z_j+v, q_j=z_j−v in product coordinates; to kill p,q_j F must satisfy Q_F(v)=C_F(v)=0, codim≥2. The other r−1 branches are nontarget and genuinely free conditional on p. If p not all kernels, each costs ≥2, total ≥2r. If p all kernels, v chart codim≥s+2 plus ≥r−1 from the q_i endpoint conditions, total ≥s+r+1≥2r. Incidence over any 2r-dimensional conormal subsystem gives independent actual projection in this symmetric specialization, then a nonempty open in the whole irreducible relative fan family. There is no joint genericity inference for two conditioned own groups.

## 2. Actual arbitrary fan routing and rank repair

Notation from prior arbitrary axis: selected d≥3, actual core a,b,c; T=a+b+c,L=T−3,S=L+1,N=abc,M=ab. At p=dk+j, 1≤j≤d−1, j highs h=k+1, l=d−j lows k, e=N−p−kL, κ=L−e, B=min(jκ,l e). Assume 0≤e≤L and nontrivial signs e,κ>0 (else ordinary grouping). Choose balanced D_i∈{floor(B/j),ceil(B/j)} outgoing counts ≤κ. B≤j l L/d. If l=1 use prior cyclic-high midpoint allocation, ordinary-first high deficit proof G and direct gates; in explicit regions below it applies. Otherwise l≥2, choose an integer fan bound 1≤s≤floor(l/2). Partition each source high's D_i outgoing slots into fans of size s except a possible smaller last (s=1 original singleton), each with one physical common p and r private q_i. Total source own labels D_i+ceil(D_i/s), and no high midpoint. Require
  D_i+ceil(D_i/s) ≤h.
All blocks independent. Number global slots 0..B−1 consecutively by source fans (within each fan consecutive). Target low t=n mod l, midpoint group t+s mod l. Since each fan size r≤s and l≥2s, all 2r roles in it are DISTINCT (two disjoint cyclic intervals). Every low receives ≤ceil(B/l)≤e targets and owns ≤e midpoints. Thus at most one transfer and at most one owned midpoint per fan in each tested group, never both. Each low's own labels fit k≥L. Every source own tuple is marginal jointly generic (all common/private endpoints free); each low own tuple generic (at most one midpoint per independent fan). All unused marks independent fresh ordinary individuals.

Fix source high i. True h full tangent blocks independent. Omit all its D_i outgoing midpoint incoming simple radials and κ−D_i ordinary incoming labels; keep every other special label. Its incoming special count ≤3B−2D_i, since an external fan r has only 2r+1≤3r labels, and a source fan only r incoming midpoints. Thus enough ordinary labels if
 p−h≥3B−3D_i+κ.
The old stronger d≥3 bound is unnecessary; use balanced D_i to get
 3B−3D_i+κ≤(3/4)(d−2+1/d)L+3+L
              =(.75d−.5+.75/d)L+3.
Here 3B−3floor(B/j)≤3B(1−1/j)+3≤3(j−1)(d−j)L/d+3; AM-GM. When d≥4 and k>L, (d−1)k+j−1 exceeds this bound (difference at least (.25d−.5−.75/d)L−3>0 for L≥483). For d=3, k>5L/4 also suffices, with difference≥.5L−3. Add retained ordinary individuals first, then each external fan by external nontarget rank 2r+1. No own midpoint. For large s this high external incidence also requires the same flatten-rank condition after ordinary preload; §4 verifies it, not only in lows. Full basis count hS+(p−h−κ)=N. All D_i selected outgoing midpoint relations literal in their shared p and private q_i full tangent blocks, independent via distinct omitted simple coordinates.

Fix low t, actual own tangent sum. Its own midpoint count m_t, incoming special count ≤3B−m_t, since each fan label shared p counted once. Add ordinary incoming independent generic labels FIRST, number at least
 M_t=N−kS−e−3B+m_t.
As in passed longer-aspect source, for c≥M/4 and c in a balanced original/reduced core, when Δ_k>0, actual ρ_k=P−2T+6−3k≥(2/3)P−2T+6>3B+e; this uses k≤N/T, TP≥9N, c≥M/4>20(a+b), d≤a,a≥162, B≤dL/4. Thus M_t≥Δ_k for every own midpoint's true Q-zero kernel. Eliminate them all before fan additions by actual generic ordinary radials. When s>4 also apply §4 flatten-rank elimination in the low. Then add each fan according to §1 external or exactly one own midpoint, zero/one target (two transfers forbidden); generic independence on its actual conditional family. Exact total including target columns is kS+(p−k)+E_t=N−e+E_t≤N, since every shared p counted once. Each original low cokernel e has E_t independent target M_i projections. Conditional rank witnesses are separate nonempty opens on one irreducible actual joint parameter family; intersect for simultaneous true high and low data.

Move ONLY private q_i chosen-axis vectors toward their own designated target low, never moving the shared p. As in passed shared-pair proof, use d fixed radial copies y⊗e_g and L actual nonradial core derivatives times varying chosen-axis vector. The selected relation uses only its own private q_i nonradial component (z_i−M_i), so derivative into target is −M_i mod existing radials. Other relations sharing p have distinct private q and no such derivative. Distinct blocks disjoint. Actual first-order on B independent high kernel directions into low cokernels rank B, so actual Schur complement yields min(dN,p(L+d)). Both signs.

## 3. First explicit region: d≥5, c≤3ab/4, fixed fans at most four

For 5≤d≤a≤b≤c≤3M/4, a≥162, original and reduced actual three-core balanced (M≥81(a+b), reduced boundary ≥M−2(a+b)+5), use exact min161 classification Git7239926c0fc68b49a6cee424e31526f08dbd4a53, Checkpoints/0284/AOP-Threshold161-Complete-ThreeFactor-Classification-Independent-Audit-20261230.md. Combine prior c≤M/4; consider M/4≤c≤3M/4. Let x=N/(T+d−3), k=floor x for nonzero adjacent remainder. Then x/T≥N/[T(T+a)] with single maximum in c, min endpoints b or 3M/4. At c=b ≥a/12. At c=3M/4 ≥(4/3)·243²/(247·249)>5/4, using a,b≥162 and (a+b)/c≤4/243, (2a+b)/c≤6/243. Thus x>5T/4, k>x−1>5L/4, k≥b+c−1, k−1≥L and true h independent via N−hS=R+(d−1)k−S>0. e∈[0,L] by exact adjacent arithmetic as prior. Reduced rank literal expected yields Δ_s and ρ as used.

For l≥2 choose s=min(4,floor(l/2)), so sum flatten ranks≥6≥s+2 automatic; no new rank elimination. The source endpoint count
 D_i+ceil(D_i/s)≤(1+1/s)lL/d+3
fits because (1+1/s)l/d≤5/4 for d≥5:
 l=2:4/d; l=3:6/d; l=4:6/d; l=5:7.5/d with d≥6; l=6:8/d with d≥7; l=7:28/(3d) with d≥8; l≥8:≤5/4 directly. Thus count≤5L/4+3<h since h>x>5T/4=5L/4+3.75. Actual ordinary omission §2 fits. Low ordinary Δ removal as above. For l=1 prior cyclic-high proof applies (outgoing and incoming midpoint source count≤3ceil(B/j)≤3L/d+3<h, refined ordinary omission and exact G high ρ bound unchanged, reduced balanced). Therefore every nonzero adjacent remainder covered, also ordinary remainder zero as before k≤x+1 gives N−kS≥(d−1)x−S>0. All ranks by whole tangent deletion/addition.

For d=3,4 this also gives an exact per-remainder terminal when the literal fan capacity holds (and l=1 other cyclic case), with k>5L/4 giving ordinary omission §2. Do not claim j1 generally beyond prior half aspect for these small d.

## 4. Growing fan rank gate: actual ordinary pure radials remove low flatten rank

For any group owning s0=k or h true generic core marks, every conormal F∈T_B^⊥ belongs to U_AB⊗C*, where U_AB is the linear system of bilinear forms annihilating all s0 projected actual AB pure marks. This is literal derivative in C direction at each actual mark. Since s0≤M in the regime used (or if s0≥M, this conormal zero and no further blocks), U_AB has dim M−s0 ≤M−k by generic pure simple span. For integer t=s−3>0, the nonzero projective forms of flatten_C rank≤t in that space have dimension at most
 t(M−k+c)−1.
Indeed rank≤t matrices are sums of t rank-one terms, parameterized by t pairs of vectors of dimension dim U_AB and c; dimension of affine image ≤t(dim U_AB+c), and projectivize the cone. The loose bound remains valid even when t exceeds one dimension. For each nonzero F, vanishing at a genuine generic independent pure mark imposes codim≥1 on that mark (pure spans W, polynomial nonzero). Consequently if the number of retained ordinary incoming individual radial labels is at least t(M−k+c), incidence excludes every such bad F after these actual radials are imposed first. This is simultaneous with true Q-zero elimination where needed: both nonempty open conditions on the exact same actual generic ordinary labels. After adding other blocks residual conormal only shrinks. Thus every nonzero residual F remains irreducible and has rank_C≥s−2, and rank_A,rank_B≥2 by irreducibility, total≥s+2 as required in §1. This applies separately to both highs and lows; high does not need Q elimination, but DOES need this rank gate for external fans.

## 5. Growing-aspect all remainders, d≥40

Assume 40≤d≤a≤b≤c≤M/(1+12/d), a≥162. The original and reduced actual cores are balanced: M−c≥12M/(d+12)≥12ab/(a+12)>11b≥2(a+b), so literal reduced boundary and min161 classification apply as in §3. Consider c≥M/4 (prior completes below). Put z=1+12/d≤13/10. Again x/T≥N/[T(T+a)] min endpoint b (≥a/12) or c=M/z, where
 N/[T(T+a)] ≥ z/[(1+2z/d)(1+3z/d)] >1+4/d.
For last strict inequality, u=1/d≤1/40 and bound z≤13/10 in denominator:
 (1+4u)(1+2zu)(1+3zu)
 ≤(1+4u)(1+2.6u)(1+3.9u)
 =1+10.5u+36.14u²+40.56u³ <1+12u=z,
because 10.5+36.14/40+40.56/1600<12. Thus x>(1+4/d)T, k>x−1>L, and k≥b+c−1,k−1≥L, true h independent, e in [0,L] for adjacent nonzero remainder, all as before.

For l≥2 select s=ceil(l/(j+2)), which lies in [1,floor(l/2)] since j+2≥3 and ceil(l/3)≤floor(l/2) for all l≥2. Source capacity:
 D_i+ceil(D_i/s)≤(1+1/s)lL/d+3≤(1+2/d)L+3<h
because l/s≤j+2 and h>x>(1+4/d)T. Ordinary omission fits §2 since k>L,d≥4. Low ordinary Q-zero elimination holds as passed longer-aspect estimate for c≥M/4. If s≤4, flatten rank-sum automatic, done.

If s>4, then l/(j+2)>4, so j<(d−8)/5<d/5, B≤j(d−j)L/d<4dL/25. For a LOW its ordinary count m≥(d−1)k+j−3B+m_t≥(.52d−1)L. For HIGH its retained ordinary count m≥N−hS−3B+3D_i (no midpoints), but N−hS=N−kS−S=(d−1)k+j+e−S, so m≥(.52d−2)L−1 using e≥0,S=L+1. This is the needed separate high lower bound. Also
 M−k≤M−x+1<M/c·(a+b+d−3)+1≤6(a+b)+1,
since c≥M/4, d≤a≤b. Hence M−k+c≤(13/10)L from c>20(a+b): indeed (13/10)L−[6(a+b)+1+c]=.3c−4.7(a+b)−4.9>0. Finally s−3≤l/(j+2)−2≤d/3−2. Thus
 (s−3)(M−k+c)≤(13d/30−2.6)L
 is strictly below even the HIGH lower count (.52d−2)L−1 for d≥40,L≥483, and below low count too. Both actual ordinary preloads therefore eliminate all flatten_C rank≤s−3 by §4, giving exact fan incidence gate. This is not an assumption of freely chosen generic flattening spaces: the bilinear derivative annihilator U_AB is actual; only retained ordinary incoming marks are independent generic in the appropriate conditional family.

For l=1 use prior cyclic-high midpoint with 3ceil(B/j)≤3L/d+3<h and exact G bound; no large fan, ordinary refined omission fits. Remainder zero true grouping as prior k≤x+1 independence. Therefore all adjacent critical ranks exact for every format in this explicit region, hence all ranks after deleting/adding actual marked tangents. Fan sizes can grow with arbitrary d; aspect upper bound M/(1+12/d) approaches M as d increases. This is still limited to the literal four-factor region and min other core dimension≥162; no universal AOP, no Lean.