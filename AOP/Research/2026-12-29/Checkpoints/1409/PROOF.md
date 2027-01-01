# Fixed arbitrary A>=4 nonperfect rational-aspect families by literal owner fan-out
2027-01-02 JST. Exact new proof candidate. Uses actual intrinsic two-binary owner subkernels and symbolic local m-owner/L-axis maximal augmented rank for all widths (p2/p3 and other accepted supported fractions), but not only cyclic whole-slot transfer. Main new feature: per-owner routing with other-owner relation coupling explicitly controlled using disjoint target last quotient axes and physical projection scaling. No arbitrary Hom, no official submission/Lean.

Let A>=4 fixed, take a supported local fraction m/L=q+p/L with gcd(m,L)=1, L>=3, arbitrary q large enough that m>(A−1)L and m>A d, where d=gcd(2,m)∈{1,2}. For example all p=2 or3, gcd(p,L)=1, q>=A−1 gives valid. Require local theorem for all source owner widths >=L and arbitrary retained rows (e.g. p2/p3 complete/remainder proofs); only independent side used.
Choose arbitrarily large integer r satisfying
  Lr+d ≡0 modm,
  a=(Lr+d)/m−A+1, b=r+a, t=b+a=r+2a ≡0 modm.
Solvable: first congruence r progression modm, t increments m+2L with gcd=d; if m even L odd, r even hence t even. Thus infinitely many r with both. Put B=t/m large, J=L B, c=t+J. Actual a>=1,a<b,t<=min(c,2b), all local row witness sizes<=b. Format (A,2,b,c), A<=b for large r.

## Literal ranks
S=A+b+c−1,N=2A b c. Since rJ−t(a+A−1)=−d B, 
 H=tS−2bc=d B>0.
Exact N/S=At−A dB/S with 0<A dB/S< A d/m<1 (t<S). Hence literal upper R_+=At all high populations t, lower R_-=At−1 with ONE low slot t−1, others high. High source core-kernel owner width a, augmented width s=a+1=(Lr+d)/m−A+2; low owner widths a−1,s−1. High target row/last r,J; low r+1,J+1. All own-core ranks as earlier.

For every complete block m selected high-width owners / L actual last axes, local augmented list independent in row r and r+1: s <= s_big−1 where s_big=(Lr+d)/m integer, and ceil(m(s_big−1)/L)<=r since m>d. Thus exact supported local independent witnesses for width s, and mixed low-source lists are literal column subsets.

## Two physical lemmas for fan-out

### Multi-donor block with mixed widths and inactive pure fillers
In one target's local block, selected derivative-assigned owner labels may come from multiple source slots (high/low). Use intrinsic chart role relabeling to designate these m (or fewer) physical labels as DIFFERENT ordinary coordinate labels in a common formal sparse witness. For each donor source separately choose same full ordinary row chart q_l=(1,t_l) tensor e_l, same ordinary physical rates into current target; high extra star vectors v_h and rates common, low choose subset omit one. Opposite target pure-star row quotient common. Then each selected owner's genuine intrinsic kernel derivative columns are exactly homogeneous high-width Cauchy augmented row columns, or subset for low; actual owner y projection chosen same local pattern. Thus independent local witnessed list even mixed donor labels. All other source row products in designated donors present physically as required; not artificial merged source, chart just same values across separate physical slots. Distinct selected labels inside same donor assigned distinct coordinate rows; all selected labels count<=m<=b.

Additional pure radial labels in this last block are chosen ONLY from donors not derivative-active in this block. Their actual physical marks are free in this block witness (own core ranks nonempty open); their projected pure core product spans row quotient tensor this last-axis block. Thus choose them successively to pad to any desired independence up to actual residual dimension, or fill it. Each block rank property nonempty open on shared unrestricted row tuples/rates, and independent proposed last projections inside assigned block. Intersect all blocks of a target, then regard resulting target rank property as nonempty open on unrestricted proposed projections. No assumption same sparse witness globally.

### Physical simultaneous target projections and offassigned vanishing
A core relation based on owner x includes C replacements at OTHER owners l, so moving only x into target would NOT isolate that kernel. However true row-projected derivative into any target always tensors SAME actual w_x last vector, even when dependent split rates of other owners l appear (actual Cauchy derivative formula). We use this exact fact.

Since c=t+J, upper target J slots A, lower one J+1 and others J, and m>(A−1)L, we have c>=sum target last quotient dimensions even lower: c−(A J+1)=B(m−(A−1)L)−1>=0 for B large. Fix actual decomposition
 C=C_* directsum Y_0 directsum ... directsum Y_{A−1}, dim(Y_j)=J_j (J or J+1),
 target own last span C0_j=C_* directsum all Y_i except Y_j, dim t_j=c−J_j.
Every original donor slot i owner last w_x lies in C0_i; its projections into all other Y_j can be freely prescribed INDEPENDENTLY, unlike arbitrary target quotient coupling in general shapes. For each donor these proposed projections generically span all other Y_j because their total dimension<=t_i; choose independent lifts spanning C0_i using C_* (kernel dimension exactly C_*). This full-rank projection condition nonempty open on unrestricted proposed label projections. Intersect with each target's previously established local rank properties, since target-specific projections independent and physical split motion rate arrays per target independent; row data shared but each rank property nonempty on product of common irreducible chart-allowed variables.

For each owner x assigned to exactly ONE target j (for its whole intrinsic kernel subspace), scale its physical projection into all OTHER target J coordinates by eta, assigned projection unchanged. Actual incoming radial columns into nonassigned targets scale eta but can be normalized by 1/eta for rank analysis, same spans for eta!=0. Row quotient and target C0_j fixed, true owner core kernel bases identified with intrinsic (T_q cap P)/Kq under independent last lifts, same row variables. Each derivative column into target j scales by that owner's projection, regardless of other-owner split rates involved in its row coefficient. Thus at eta=0 formal normalized incoming span unchanged and derivative from unassigned owners to target vanishes. For finite eta avoid zero joint projection rank (rational polynomial nonzero at eta=1), choose actual independent lifts as above. The induced kernel→coker matrix in fixed target quotient modulo normalized radial span tends block diagonal by assigned target in eta limit. If each target assigned derivative list plus all pure incoming radials is independent (lower) or spans (upper), corresponding diagonal map injective/surjective; finite nonzero eta gives actual global induced rank. Then finite split-coordinate perturbation tau Schur yields actual secant tangent rank. Each original owner moves split mark e_i to e_i+tau sum_{j!=i}lambda_{x,j}e_j, genuine shared rate vector. No arbitrary Hom or independent same-owner projected columns.

## Upper all high
Assign every donor owner kernel to whole cyclic successor (can use either simple cyclic or preceding general lemma). Each target receives t=mB derivative-assigned owner labels, partition into B groups m over L axes, actual local independence. Each group pure filler capacity
 C_min = r L−m s = m(A−2)−d >=m for A>=4,m>d.
Other A−2 slots inactive in all these blocks supply total (A−2)t pure labels, exceeding total capacity B C_min by dB=H. Allocate enough inactive pure labels to fill every block, remaining labels arbitrary projections (already full). Every target actual augmented assigned+all incoming span. At finite physical split derivative, upper full ambient rank.

## Lower one low slot: exact owner routing
Let N_h=A−1 high slots numbered1..N_h, low slot0. Fix special high donor 1 and special high target N_h (distinct). Set low-owner derivative counts for high targets j<N_h:
 l_j=m ceil(d B/m) (multiple m);
 l_N=t−1−sum_{j<N_h} l_j (≡−1 modm).
For sufficiently large B, all l_j≥dB (j<N), l_N>=dB−1, all positive <t; this uses m>A d. All low donor's t−1 owner kernels assigned to high targets with these counts. Each high target gets exactly t assigned derivative owners (remaining high labels). Low target gets t−1 high owners. Special donor1 sends ONE owner kernel to target N, its other t−1 to low target. Remaining N_h−1 high donors each supply t labels, all in m-multiple blocks. Required high demand at every high target after special singleton = t−l_j (j<N), t−l_N−1 (j=N), all multiples m. Integral bipartite allocation in units m from remaining high donors to high targets, exclude own target: total supply equals demand, each singleton target demand<=t and has at least N_h−2>=1 eligible donors, any subset of >=2 distinct targets sees all remaining donor types. Hall (integer flow) gives allocation exactly. No self-routed derivative owner.

High target j: its t labels form B groups of m; every group from one donor except target N exactly one mixed group of m−1 low +1 special donor1. All other groups low-only or one high donor. Use mixed lemma actual local independent augmented lists. Capacity for inactive pure radial labels in a block
 C_B = rL−sum owner augmented widths = m(A−2)−d + (# low labels in block) >=m.
Total capacity at high target (A−2)t−dB+l_j >= (A−2)t−1 = needed pure-only incoming labels (R_-−target pop−assigned derivative count). Pure labels from inactive donors per block sufficient as proved next.

### Exact radial filler Hall at high targets
Incoming donor type i pure-only count f_i=t_i−n_i where n_i assigned derivative labels into this target. Blocks allowed for this type iff donor not active. In a target with only homogeneous blocks, a donor's nonactive blocks count B−n_i/m, capacity>=t−n_i>=f_i. Any subset of >=2 donor types eligible for every block. Total capacity above. Thus Hall.

Target N has one mixed block active low and special donor1, capacity C_mix=m(A−1)−d−1. Low donor n=l_N, its nonactive homogeneous blocks count (t−l_N−1)/m, capacity>=t−l_N−1=f_low. Special donor1 n=1, nonactive B−1 homogeneous blocks capacity>= (B−1) C_min >= t−1=f_1 for sufficiently large B since C_min>m. Other high donors n_i multiples m and not active mixed block, same singleton bound. Any subset of >=2 donor types eligible every block except precisely pair {low,1} misses mixed block. For that pair required f_low+f_1=2t−l_N−2. Capacity excluding mixed minus requirement
 (A−4)t−dB+2l_N+2−C_mix >= dB−C_mix >=0
for B large (A>=4,l_N>=dB−1). All Hall inequalities exact. Integral assignment of actual pure radial labels to inactive blocks exists; choose their literal projected products successively independently there. Thus each high target assigned augmented + all incoming pure radial labels actually independent.

### Low target
It receives t−1 assigned derivative owners all from special high donor1. J+1 target last axes: B complete L-axis blocks, omit one label from last block, plus one empty axis. At actual row r+1 all selected augmented lists independent (retain extra row, subset). Pure-only labels: one remaining special donor1 label (place into empty-axis block, no active donor), and A−2 other high donors t labels each (inactive every block). Total capacity sufficient: assigned own-kernel dimension (t−1)a, numerical target coker after all radials (r+1)(J+1)−(A−1)t, difference
  −H+b+J+1>0
using rJ=t(a+A−1)−H. Empty-axis capacity≥1. Thus place remaining inactive pure labels independently in residual capacities, no donor conflict. All incoming pure radial labels used exactly, actual independent.

## Final rank
At lower all true incoming radials independent modulo own core in each target, so full split kernel exactly direct sum of actual own core kernels, further intrinsic per-owner decomposition. Assigned augmented independence in each target proves block injections modulo true radials. Apply physical simultaneous projection+eta lemma to get injective global true derivative despite cross contributions from other owners' rates. Finite tau gives lower full column rank. Upper span as above. Terracini/subset/append all ranks expected.

Aspect as r grows: b≈(1+L/m)r, t≈(1+2L/m)r, c=t(1+L/m), thus c/b→1+2L/m. For each fixed A>=4 and supported rational fraction q+p/L with q sufficiently large (m>(A−1)L, m>Ad), infinitely many nonperfect shapes, not only A varying near3. This is genuine central rational (near-square for large A) fan-out. Does not resolve m<=(A−1)L where simultaneous disjoint target quotient axes unavailable, A=3 lower pure fillers need stronger Hall, or arbitrary all formats. No numerical rank or Lean.
