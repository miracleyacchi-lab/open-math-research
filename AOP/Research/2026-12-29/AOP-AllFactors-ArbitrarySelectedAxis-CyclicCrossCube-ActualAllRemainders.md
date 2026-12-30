# Arbitrary selected axis: cyclic cross-cube routing, ordinary radial elimination of the cubic kernel, exact all remainders

Status: full mathematical proof candidate for independent audit. Uses independently passed actual three-factor conormal/curve lemmas and their exact incidence from the ternary j1 proof AOP-AllFactors-TernarySelectedAxis-OneHighTwoLow-CrossCube-ActualTransfer.md (root independent PASS), with the precise extensions below. The earlier ternary j2 allocation is independently passed as well, but no arbitrary-axis inference was made there. The result here is a genuine all-rank theorem for actual four-factor formats (d,a,b,c), 3≤d≤a≤b≤c≤ab/4, a≥162, allowing d arbitrary up to a (not only fixed small d). No universal AOP or Lean conclusion.

## 1. Quotient lemmas and a new three-radial case

Keep Y=P(A)×P(B)×P(C), N=abc, T=a+b+c, L=T−3, S=L+1, P=ab+ac+bc. For a generic s-tuple of actual pure own core marks B_s (s=k or k+1 below), assume s≥b+c−1, s−1≥L, true direct T_{B_s}. By the audited ternary j1 source §1(i), every nonzero F∈T_{B_s}^⊥ is irreducible (partition of variable support, actual generic full spark). By its §1(ii), at any chosen actual own mark z, the quadratic Q_F in the anchor product chart is either zero or irreducible: the proof eliminating nonzero reducible Q uses only s≥b+c−1 and full spark, not reduced full rank. The cubic C_F cannot be zero for nonzero F (if zero the chart quadratic has zero derivative at all s−1 other generic affine chart vectors spanning the chart; hence zero). If Q_F is nonzero, it cannot divide C_F, by multihomogeneous irreducibility of F and localization at the anchor coordinates, as in the audited proof. Thus irreducible nonzero Q and coprime C are available as soon as Q-zero has been eliminated on the actual remaining conormal subspace.

The dimension of its original Q-zero kernel at own z is EXACTLY
 Δ_s=N'−τ_red(s−1), N'=(a−1)(b−1)(c−1),
where τ_red is the true reduced-core affine tangent rank. Indeed Q_F=0 means homogeneous F factors through the actual reduced tensor quotient by the kernels of the three anchor factor lines, and singularity at each of the s−1 other own marks is precisely annihilation of their genuine projected reduced tangents. Those projected other points are generic actual pure reduced points. This also follows directly from the audited reduced-osculating projection identity. For all finitely many selected own z simultaneously their kernel dimension is this literal one.

If we impose m≥Δ_s independently generic actual simple radial evaluations FIRST, before the special cube endpoint pairs, these eliminate every nonzero element of each such Q-zero kernel. For fixed ordinary own generic data, sequential pure evaluations have independent restriction on any fixed finite linear system until its dimension is consumed, since pure tensors span W. The nonempty open for each finitely many anchor z intersects simultaneously. This is not an assumption of arbitrary generic Hessians: the actual linear system is restricted by actual ordinary radials. Subsequent conormals only shrink. The own-midpoint two-radial rank lemma of ternary j1 §2 then applies verbatim to add endpoints p,q of an actual generic diagonal curve through fixed own z, for any present quotient codim≥2 with these eliminated kernels. Uniform proof via symmetric directions gives Q_F(v)=C_F(v)=0 codim≥2 and projective 2D system incidence. The irreducible endpoint parameter fiber through z remains the genuine one.

For external midpoint and endpoints (none owned by the tested group), the audited §3 of the same source gives rank four for p,q,z,M (where M is the low-projected selected high relation component) in any quotient codim≥4 whose nonzero conormals are irreducible. We also need **rank three for p,q,z alone** in any such quotient codim≥3. Choose a 3-dimensional conormal subsystem. For fixed nonzero irreducible F, let Z={F=0} and write the actual curve Γ(t)=⊗(p_i+tβ_iq_i). Vanishing at p,q,z=Γ(1) requires p,q∈Z (codim2), and A(β)+B(β)=0, with A linear and B quadratic mixed. If A,B are not both identically zero, this is a nonzero polynomial (distinct homogeneous degrees) on the β torus, costing ≥1. If both identically zero, the endpoint pair stratum has codim≥2 in Z², proved in the audited fixed-F incidence (generic p has all three nonzero partials, exceptional p plus some nonflatten-kernel component costs one each, all three flatten kernels cost≥2). Thus for every fixed F the triple-value vanishing locus has codim≥3 in the full curve parameter space. Incidence over the projective 3-dimensional system (dimension2) gives generic independent rank three. This invokes the actual common curve parameters, not three arbitrary independent pure marks.

## 2. Counts for an arbitrary selected dimension d≥3

Put j high coordinate groups (h=k+1 own actual full marks) and l=d−j low groups (k own each), 1≤j≤d−1. Total p=dk+j. Define
 e=N−p−kL=N−k(L+d)−j, κ=L−e, B=min(jκ,l e).
Assume 0≤e≤L, k≥3L, and the true pure h generic core tangents independent. Exact high formal columns hS+(p−h) = N+κ, low kS+(p−k)=N−e. If e=0 or κ=0, straightforward grouping of generic pure tangents and incoming simple radials already proves expected rank. Suppose e,κ>0.

Choose integers D_i for each high (outgoing selected relation count), as equally spaced as possible floor/ceil(B/j), so 0≤D_i≤κ and sum B. Choose integer capacities E_t≤e for each low as destination, sum B. Route these individual source triples to targets by any matching of the finite lists (complete high→low possibilities). For each select disjoint actual diagonal curve triple with p_j,q_j OWNERS in the source high and z_j OWNED BY A THIRD GROUP distinct from source and target. These middles are assigned as follows:
- j≥2: order the high groups cyclically, send every source midpoint to the next high. Then a high's midpoint count m_i=D_{prev}≤κ and lows have no own midpoint.
- j=1: there are l=d−1≥2 lows. Order those lows cyclically and send each triple midpoint to the next low after its target. Then a low's midpoint count m_t=E_{prev}≤e; high owns no midpoint. 

No source and target share a midpoint group, so every targeted low sees the literal triple as external. No physical marked label is used twice, all assigned counts are feasible: each high owns 2D_i endpoints plus m_i midpoints ≤3L≤k<h, each low owns at most L midpoints≤k. Every remaining owner mark is a fresh independent generic individual pure point. Each group's own data marginally jointly generic: endpoint pairs in source from independent curve parameters, midpoints from other independent triples, and separate individual marks. The FULL parameter family is irreducible; its relative curve families conditional on own midpoint(s) are the actual irreducible product-line choices through those midpoints. We only use nonempty opens separately in these genuine marginals/conditional families, then intersect on the full parameter space.

The elementary exact inequality
 B≤j l L/d≤dL/4
follows by comparing e to jL/d: if e≥jL/d use jκ, otherwise use l e; then AM-GM jl≤d²/4.

## 3. Real high pivot bases with ordinary-first elimination

Fix high i. Its h own actual tangent blocks span independent T_H. Each outgoing midpoint z_j (D_i of them) is literally in T_{p_j}+T_{q_j}⊂T_H, with opposite cube star components M_j,z_j−M_j. These incoming midpoint simple columns are omitted. The incoming special labels of all triples are:
 one z per outgoing triple (D_i), two endpoints per own midpoint (m_i), and three labels for every other triple. Count 3B−2D_i−m_i. All incoming labels not special are generic ordinary individuals. Omit another κ−D_i ordinary incoming labels, preserving ALL other special labels (own-midpoint pairs and external triples). This is feasible because p−h=(d−1)k+j−1≥3B+κ, from k≥3L, B≤dL/4, d≥3. The number of ordinary simple labels RETAINED in the high basis is exactly
  M_i=p−h−(3B−2D_i−m_i)−(κ−D_i)
      =N−hS−3B+3D_i+m_i,
where p−h−κ=N−hS.

Condition the generic true own marks of this high. The retained ordinary incoming labels are independent generic individual points, independent of the own data and all nontrivial curve choices. Add these M_i ordinary radials FIRST to T_H, independently until capacity. If m_i>0, require M_i≥Δ_h as in §1; then these initial labels eliminate every own midpoint's true Q-zero kernel simultaneously. After this, add incoming endpoint pairs for all m_i own midpoint curves via §1's actual two-column lemma (conditional independently on own z). Add the external triples of other curves via §1's rank-three lemma. Count fits exactly N: hS+(p−h−κ)=N. At each addition codimension is at least its block's size by that count; all relevant residual conormals are subspaces of T_H^⊥ and the eliminated Q-zero subsystems. This gives a nonempty open of genuine full pivot basis in this high, not an artificial independent assignment; all highs' opens later intersect. In j=1 high has m_i=0, so no Δ condition is needed.

Each selected D_i omitted outgoing midpoint has a literal kernel relation with its two full source endpoints, and these two component expressions lie in the specified true pivot basis (full own blocks). Distinct outgoing relations have distinct omitted coordinates, and pair endpoints are disjoint, so these D_i selected high relations are independent. The high slice is full with original kernel κ, even when D_i<κ.

## 4. Actual low bases, targeted transfers and physical movement

Fix low t. Its k own actual tangents independent T_L and generic as a tuple. Incoming special labels: two endpoints for each of its m_t own midpoints, three for every other triple; count 3B−m_t. Desired extra transfer columns M_j are E_t, all from external triples (target not midpoint group). Every remaining incoming ordinary individual is genuine independent generic. Add these ordinary radials FIRST, number
 M_t=p−k−3B+m_t=N−kS−e−3B+m_t.
If m_t>0 require M_t≥Δ_k to eliminate the actual Q-zero kernel at each own midpoint. Then add each incoming own-midpoint pair by §1's two-column argument, every nontarget external triple by rank-three, every target external triple by rank-four (three actual incoming radials plus M_j). Count kS+(p−k)+E_t=N−e+E_t≤N. Thus sequential actual generic independence holds on nonempty open for this low; conditioning only its true own values and ordinary individuals leaves the independent actual curve choices of the respective types. At no step do we claim conditional independence between all groups' quotients. The simultaneous intersection of all j high and l low rank opens on the full irreducible genuine parameter family is nonempty. In particular each original low slice has independent columns and true codim e; its E_t target transfer columns project independently.

Now physical movement: for each selected triple, move the chosen-axis factor of source p_j from its high coordinate toward its designated low coordinate by ε, leaving q_j,z_j and all other chosen-axis coordinates fixed. For each actual pure marked core y, choose d fixed radial columns y⊗e_g plus L genuine nonradial core derivative columns times its varying chosen-axis vector; this is a genuine basis of its full affine tangent at every ε. Therefore radial copies used as simple columns in all other groups do not move. In each selected source relation only the p_j nonradial component travels to the target low. Its projected derivative is M_j modulo its radial there (up to common sign). The selected relations of other triples use disjoint nonradial own endpoint blocks, so have no such unwanted derivative. On the direct sum of the B selected genuine kernel directions, the derivative into the direct sum of original low cokernels has rank B (by target independent M_j projections). Pivot elimination/Schur complement of the actual grouped matrix then yields true rank at least dN−l e+B for some small nonzero common ε. Exact expected dimension equals this because p(L+d)=dN−l e+jκ and B=min(jκ,l e). The ambient/parameter upper bound gives equality. Both signs including mixed perfect.

## 5. Exact sufficient elimination inequalities from true reduced ranks

Assume the actual reduced core is balanced with known full expected ranks; in our explicit region §6 it is. If Δ_s>0, then Δ_s=N'−(s−1)(T−5), hence
  ρ_s=N−sS−Δ_s=P−2T+6−3s.
If Δ_s=0, actual elimination already holds regardless of ρ_s displayed formula, and no inequality is needed.

For j=1, only lows may own midpoints. It suffices when Δ_k>0 that ρ_k≥4L, since B≤κ≤L and e≤L, so e+3B−m_t≤4L. This follows under §6:
 ρ_k=P−2T+6−3k ≥ P−2T+6−3N/T
      ≥ (2/3)P−2T+6 ≥ (2a/3−2)T+6 ≥4L.
Here k≤N/(T+d−3)≤N/T, TP≥9N by AM-GM, and P≥aT because P−aT=bc−a²≥0. For j≥2, only highs own midpoints. Suffices for all such highs when Δ_h>0 that
 ρ_h=P−2T+3−3k ≥ (3/4)(d−2+1/d)L+3.
Indeed
 3B−3D_i−m_i ≤3B−3floor(B/j)
              ≤3B(1−1/j)+3
              ≤3(j−1)(d−j)L/d+3
              ≤(3/4)(d−2+1/d)L+3.
The last is 4(j−1)(d−j)≤(d−1)².

To prove the sufficient inequality uniformly for 3≤d≤a≤b≤c, a≥162, define
 G=P−3N/(T+d−3)−2T−(3/4)(d−2+1/d)(T−3).
It is increasing in b,c on b,c≥a: e.g.
 ∂G/∂b = a+c−3ac(a+c+d−3)/(T+d−3)²−2−(3/4)(d−2+1/d)
 ≥ a+c−3ac/(2a+c)−2−3a/4 ≥ a/4−2>0
since c≥a, T+d−3≥2a+c. The c derivative symmetric. It is decreasing in d≥3 up to a, since
 ∂G/∂d=3N/(T+d−3)²−(3/4)(1−1/d²)(T−3)
 ≤T/9−(2/3)(T−3)<0
by N≤T³/27 and large T. Therefore minimum at b=c=d=a=n. Exact evaluation:
 G_min = 3n(n−3)/(4(4n−3))−27/4+9/(4n)>0 for n≥162,
since first term >3(n−3)/16. Using k≤N/(T+d−3), this proves the required ρ_h inequality. In both j cases actual retained ordinary count meets Δ (when needed) by these literal estimates. This is the key elimination of the reduced-full gate: actual ordinary pure radials handle the reduced cubic-only kernel before any chosen own endpoint pair. No injectivity of the original Hessian coefficient map is inferred where Δ>0.

## 6. Explicit all-rank theorem for a broad four-factor region

Let 3≤d≤a≤b≤c≤ab/4, a≥162. Set x=N/(T+d−3), generic critical rank near d x. If p=dk+j with 1≤j≤d−1 is either floor(d x) or ceil(d x), k=floor x. R=N−k(T+d−3) is an integer, 0<R<T+d−3, and e=R−j. Adjacency gives j−1<dR/(T+d−3)<j+1 (or equality to j for perfect); hence R≥j because T+d−3>d. For j=d−1, R≤T+d−4=L+j. For j≤d−2, R<(j+1)(T+d−3)/d<j+1+L, giving R≤j+L. Thus 0≤e≤L.

The size gate k≥3L: x/T≥N/[T(T+a)]. In c, the right side ab c/[(a+b+c)(2a+b+c)] has derivative of sign (a+b)(2a+b)−c², so its minimum on [b,ab/4] lies at either endpoint. At c=b it is ≥a/12≥13.5. At c=ab/4, it is
 4/[(1+4/a+4/b)(1+4/a+8/b)] ≥4·81²/(85·87)>7/2.
Thus x>7T/2, k≥x−1>3L. This gives k≥b+c−1, k−1≥L, and all label capacity gates. Original and reduced three-factor cores are genuinely balanced because c≤ab/4 and a,b≥162 imply ab≥81(a+b); reduced c−1≤(a−1)(b−1)−((a−1)+(b−1)−2) as well. Use the exact independently accepted three-factor min161 balanced rank classification: Git 7239926c0fc68b49a6cee424e31526f08dbd4a53, AOP/Research/2026-12-29/Checkpoints/0284/AOP-Threshold161-Complete-ThreeFactor-Classification-Independent-Audit-20261230.md. In particular h pure tangents actually independent because N−h S=R+(d−1)k−S>0, and reduced Δ_s has the exact formula used in §5, whether or not zero. There is no assumed reduced full rank.

For remainder j=0, grouped equal k per selected coordinate gives min(dN,dk(L+d)) by actual k pure independent tangent blocks and (d−1)k independent actual simple columns per slice up to capacity; simultaneous rank opens. At an adjacent critical multiple dk, k≤x+1, and N−kS≥(d−1)x−S>0 by x>7T/2, so this original pure independence is indeed available. Thus all adjacent critical ranks in the explicit region are proven by the genuine grouping or cyclic transfer. Deleting actual whole marked tangent blocks from lower critical independent witness proves all lower parameters, and adding marks to upper full witness proves all larger. This is a mathematical all-rank result in the stated actual four-factor region, pending independent audit; H3 remains stopped, no Lean or global AOP claim.