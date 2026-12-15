# G53 — universal scalar routing, sparse fractional forest, and genuine lane transfer
2026-12-15 JST. Paper proofs (M), exact finite-field checks (C); not full H3, no Lean run. No claim of nonoverlap with all historical/parallel H3 regions.

## 0. Target
Let 3≤A<B, L=A+B−2<C<(A−1)(B−1), R=ceil(ABC/(C+L)), E=AB−R, sigma=RL−EC≥0. We seek full span of R genuine Segre tangent spaces in X⊗Y⊗Z over C, dimensions A,B,C. This suffices for the expected generic rank, by the tangent/dominance criterion and the dimension lower bound. The usual bounded integer witness follows by a nonzero ABC-minor, polynomial degree at most 2ABC, specializing each factor coordinate on {0,...,2ABC}. The finite grid lemma is successive univariate interpolation; no rationality assumption on the complex specialization. See Friedland arXiv:0805.3777 and the official target recorded in the shared ledger.

R>C because C+L<AB, R>AB/2 because C>L. E=floor(ABL/(C+L))≥L. Divide R=Am+q, 0≤q<A, n=A−q, k=B−m. Choose balanced M_h=m or m+1 (n low, q high), K_h=B−M_h. Then m≥k−1, and all K_h≥1. In the mixed case k≥2. For a uniform case omit the nonexistent high type. Let T0=R−C.
Define the raw residual demand
 D_g=(K_g−1)(C−M_g)−T0=K_g C−R−(K_g−1)M_g,
and Δ_g=max(0,D_g). These are the residual dimensions after counting own B-arms and projected ordinary rows, in the scalar counting relaxation. Let s_h=M_h(M_h−1), u_hg=M_h(K_g−1) for g≠h, u_hh=0. These are row units, not independent arbitrary geometric rows.

## G53A. Universal integer scalar transportation
For EVERY strict H3 shape there exist nonnegative integers x_hg≤u_hg with column sums Δ_g and row sums ≤s_h.
Proof. The complete bipartite capacitated network (diagonal absent) has two permutation types. The aggregate network has at most two source types and two sink types. Its source/sink totals are sums over each type and its edge capacities are sums over allowed ordered pairs. A feasible aggregate real flow lifts by giving each allowed ordered pair the same fraction of its type-edge capacity, so individual row/column totals are balanced. Conversely aggregate any flow. Once real feasibility is established, integrality follows from integral max flow on the original graph. The cuts to check are all targets, the low type only, and the high type only. For all targets every source can spend its entire supply because sum_{g≠h}(K_g−1)−(M_h−1)=E−L≥0.

### Total cut
Write S=sum s_h; sum D_g=S−sigma by expansion. Set C*=RL/E≥C, keeping R,E fixed. D_g is increasing in C, so enough to show every D_g(C*)≥0. Uniform case follows from equal demands and sum D_g(C*)=S. In mixed case D_low−D_high=C*+k−m−2≥0: C*≥C≥A+B−1 and m≤B−1. For k=2, E=2A−q≥L=A+B−2 and A<B imply B=A+1, q=1, E=L, C*=R, D_high=0. For k≥3 put F=E D_high(C*)=(k−1)RL−RE−(k−2)(m+1)E. Substituting R=Am+q,E=Ak−q,L=A+m+k−2 gives
 F(q)−F(1)=(q−1)[A(m−1)+k²−2k+m(2k−3)+q+1]≥0.
F(1) is concave in A (coefficient −m). For u=m−k+1≥0, v=k−3≥0, the endpoint A=3 is
 3u²v+6u²+6uv²+23uv+18u+3v³+15v²+20v+4.
At A=B−1 it is
 (k−2)[u³+(4k−6)u²+(5k²−17k+13)u+2k³−12k²+19k−9].
For k≥4 the constant is 2(k−4)^3+12(k−4)^2+19(k−4)+3>0 and all other coefficients positive. For k=3,u≥1 the bracket is positive. The exceptional k=3,u=0 has m=2,B=5,A=3 or 4, F(1)≥−6 and q>A/2 by R>AB/2; the displayed q increment is ≥6. Thus F≥0. Therefore sum Δ_g(C*)=S and sum Δ_g(C)≤S.

### Low cut
q=0 is uniform and total suffices. Put c0=k−1 and s=n c0. Capacity to the low type is n m min(m−1,(n−1)c0)+q(m+1)min(m,n c0). If D_low≤0 there is nothing to prove. If s≤m, both edges unsaturated by supply and the sum of raw edge caps covers nD_low since D_low=c0(R−m)−kT0. If (n−1)c0≥m−1, both supplies saturated and total suffices. Otherwise s>m, (n−1)c0<m−1; x=s−m satisfies 1≤x≤k−2. Relative to raw edge caps, only the high sources lose q(m+1)x. We have E−L=x+(q−1)(k−2)≥qx. Since T0≥R(E−L)/E, n k T0≥q(m+1)x follows from nkR≥(m+1)E. Indeed n≥2 here (m≥k−1); the difference is nk(nm−m−1)+q(m+1)(nk−k+1)≥0. This proves the low cut.

### High cut
If q=0 or D_high≤0 trivial. Use c1=k−2,s=q c1. Capacity is n m min(m−1,s)+q(m+1)min(m,(q−1)c1). If s≤m−1 use raw edge caps and D_high=c1(R−m−1)−(k−1)T0. If (q−1)c1≥m use total supply. Otherwise x=s−(m−1) lies in [1,k−2], and only low sources lose n m x. Now E−L=x+(n−1)(k−1)≥nx, and q≥2. q(k−1)T0≥n m x follows from q(k−1)R≥mE, whose difference is nm(q(k−1)−k)+q(k−1)(q(m+1)−m)≥0. All cuts hold.

## G53B. Sparse split-forest theorem
Augment a feasible integral transport with one waste target, capacity s_h per source, demand S−sum Δ_g (omit if zero). All row sums equal s_h. On the bipartite graph of edges strictly between zero and capacity, eliminate cycles using an alternating ± integral change of maximal length allowed by capacities. This preserves marginals, brings at least one edge to a bound and never creates a new interior edge. Eventually the interior support is a forest: at most 2A−1 edges without waste, 2A with waste.
For a source h, all capacities and row sums are multiples of M_h. Let p_h be the sum of its nonzero remainders (mod M_h) divided by M_h. This is an integer, and with d_h nonzero remainders, p_h≤d_h−1 if d_h>0. The nonzero-remainder graph is a subforest of the interior graph, hence sum p_h≤(#target vertices incident to remainder edges)−(#nonempty components)≤A−1 without waste, ≤A with waste. These p_h are the number of M_h-row packets requiring splitting, including waste. All other packets are whole. This reduces the arithmetic joining budget, but does NOT construct simultaneous tangent rows for each part.

## G53C. Whole-direction architecture cannot be universal
For parameters n0≥2, p≥max(3,n0), t≥max(2n0+1,n0²+1), set
 A=p n0, B=p t+1, m=(p−1)t−n0+1, C=p m+1, R=n0 C.
Then R=Am+n0 and E=n0 L, sigma=0. A<B, C−L=p((p−2)t−2n0+1)+2>0. C<(A−1)(B−1) follows by direct substitution (difference p[(p(n0−1))t+n0−1]−1). Both mixed types present, k=t+n0. R mod B is n0(2−p n0) mod B, nonzero since 0<n0(pn0−2)<B. All raw demands nonnegative by G53A. For the high target
 D_high=m(m−p+1)−(n0−1)>0,
 D_high mod m=m−n0+1.
Any sum of whole packets m·a+(m+1)·b must have b≥m−n0+1. Its minimum is (m+1)(m−n0+1)>D_high, since the difference D_high−minimum=(n0−p−1)m<0. With sigma=0, S=sum D_g, so all raw demands must be filled exactly: no whole-direction-only graph assigning the M_h-row packets to single recipients can do this. This is an obstruction to that architecture, NOT a defect of the Segre tangent map. G53D proves H3 throughout this very family.

## G53D. Genuine lane transfer — a sufficient condition and general infinite theorem

Use different notation n0=floor(R/C), r=R−n0 C, T=ceil(R/C), f(t)=t(L−t+1).
Assume
 E≤n0 L, A≥3T, min K_h=B−ceil(R/A)≥2T−1.
Then H3 holds. This also works with A≥2T if C even, or C odd with a present lane size t such that E≤f(t), or the sum of the three smallest lane sizes ≤A. No divisibility, perfect-budget, or parity condition in the A≥3T case.

### General lane mechanism
Assign each of the R original owners a lane l∈{1,...,C}, each lane with t_l∈{n0,n0+1} distinct sources H_l⊂{1,...,A}, source h has balanced total M_h owners. Choose a permutation π of lanes, with disjoint H_l,H_{π(l)} whenever π(l)≠l. Inactive source g has K_g≥t_l. Write δ_l=max(0,E−f(t_l)). Assume for predecessor j=π^{-1}(l)≠l
 δ_l≤ sum_{g∈H_j} min(t_j−1,K_g−t_l),
and δ_l=0 for singleton cycles. We prove full span.
Let x_hi=e_h+λ v_hi, y_hi arbitrary generic in Y, z_hi=e_l+ε a_i e_{π(l)} (a_i distinct on each lane; singleton scales the same e_l). Here i indexes owners of source h, and lane and a_i are those of that owner. At λ=0, all Z-arms span ⊕_h e_h⊗U_h⊗Z, where U_h=span(y_hi) has dimension M_h. Quotient by this RC-dimensional space is (⊕_g V_g)⊗Z, V_g=Y/U_g with projection P_g. Retain the following limiting quotient rows at each owner (h,i):
* B-arm: V_h⊗z_hi.
* ordinary A-arm at g≠h: P_g y_hi⊗z_hi in g coordinate.
* derivative for j≠i at the same source h: (⊕_g (v_hj,g−v_hi,g) P_g y_hj)⊗z_hi.
The last row is genuine: subtract the B-arm direction y_hj at point (h,i) from the Z-arm direction z_hi at point (h,j) and divide by λ. For nonzero λ this belongs to the original span; at λ=0 take its quotient. Thus full quotient rank for some ε≠0 gives full original rank for generic λ, by including independent Z-arms and a nonzero minor. These are limits of actual rows, not a relaxed independent-vector model.

Retain at lane l all its B-arms, ordinary rows to inactive sources, and derivative rows; at ε=0 these live in lane l. Count: sum_{h∈H_l}(K_h+M_h−1)+t_l(A−t_l)=f(t_l). Ordinary rows to other active sources were omitted: for h,g∈H_j with h≠g, take the ordinary row at h into g and subtract the B-arm vector P_g y_hi at the owner of g in that lane. Calling that owner i', division by ε yields exactly
 (a_i−a_i') P_g y_hi⊗e_{π(j)}
in g coordinate. These are genuine repair rows, with no double counting: each uses a previously omitted ordinary row and a retained B row. Division by ε is a change in the limiting λ=0 quotient at ε≠0; one takes the λ limit last at fixed nonzero ε in the original tangent map.

At receiving lane l, distribute δ_l repair labels across g∈H_j, using δ_g≤min(t_j−1,K_g−t_l), selecting distinct labels h∈H_j\{g} for each g. This is possible by the displayed capacity condition. Since H_j∩H_l=∅, all receiving g are inactive. At ε=0 the active B-arms alone fill their own V_h, and the ordinary rows supply t_l generic distinct projections in each inactive g. Remaining capacities are K_g−t_l−δ_g. Their sum is ≤sum_{h∈H_l}(M_h−1), by the formula for f(t_l) and δ_l. Select distinct current-lane derivative labels (h,j') and send each to one remaining capacity unit g: for the current source h's unique owner i in lane l, specialize v_hj'−v_hi=e_g for each chosen derivative. Distinct j' impose independent assignments for that one lane. For each inactive g the projected ordinary, selected derivative, and repair vectors originate in pairwise distinct owner labels outside g's own U_g: the two current labels sets are distinct; earlier-lane repair labels lie in disjoint sources. A generic Y therefore makes them a basis of V_g. This proves existence of a nonzero lane minor in shared Y,v parameters, independently for every lane. No need for one v assignment to satisfy all the specialized choices: the finitely many nonempty Zariski opens intersect in the irreducible product of Y,v affine spaces. Choose simultaneous generic parameters. At ε=0 the retained and normalized repair rows have full rank EC by the direct sum of lane minors. Hence some nonzero ε has full quotient rank, then some nonzero λ has full actual rank ABC. This also justifies all singleton lanes (δ=0, no repair needed).

### Balanced scheduling for uniform sufficient conditions
Lane sizes are n0 or n0+1 in counts C−r and r. For A≥3T, form a graph with each lane a clique of its owner slots, fully join consecutive lane cliques on a cycle. Maximum degree ≤3T−1. The Hajnal–Szemerédi equitable coloring theorem gives a proper equitable A-coloring, because A≥Δ+1 (colors correspond to sources). Each count is floor(R/A) or ceil(R/A). Take cyclic successors. For A≥2T, pair lanes into 2-cycles, and if C odd remove one lane of size satisfying E≤f(t) as singleton, or group the three smallest lanes as a 3-cycle if their total size ≤A. The slots of each component form a clique of size ≤A; assign the slots of these cliques consecutively cyclic modulo A, ensuring balanced colors and disjoint successive sets. In all cases min K≥2T−1 implies enough room for t_l ordinary labels and t_j−1 repair labels (if T=1, K≥1). Since f increases for t≤T (A≥2T, B>A), E≤n0 L implies δ_l≤n0(n0−1). Every nonsingleton predecessor has t_j≥n0, so sum of its repair caps is at least n0(n0−1). All gates hold.
For G53C, T=n0, A=p n0≥3T, min K=t+n0−1≥2T−1, and E=n0 L. Thus the genuine lane theorem proves H3 for the whole arithmetic obstruction family, without splitting any fictitious direction rows.

## References and status
Friedland, arXiv:0805.3777, Conjecture 5.1: https://arxiv.org/abs/0805.3777.
Hajnal–Szemerédi equitable coloring: Kierstead–Kostochka, A short proof of the Hajnal–Szemerédi theorem on equitable colouring, https://doi.org/10.1017/S0963548307008619 (use the theorem, not a numerical coloring search).
Dependency G48C normalized true derivative (also proved above); G49–G52 quotient/graph results retained but not required for G53D.
Open: global geometric realization of G53A/B, joint partial directions and common-component constraints, negative E>floor(R/C)L and short-axis/low-K complement of G53D (some covered by other ledger results), general Gale, unrestricted H3, formal/official acceptance. Local graph obstructions are not H3 counterexamples.
