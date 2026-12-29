# Low k, arbitrary remainder: overlapping scalar low systems and variable high occupancy

30 December 2026 JST. Mathematical proof candidate. This resolves the fractional star-packing obstruction under explicit broad rank/room/base-locus gates, including k<σ and nondivisible κ/σ. It uses the accepted projective section/actual star and matrix-space geometry, and the curve-boundary addendum AOP-LowK-StratifiedSection-CurveBoundary-Bertini-Addendum.md (separate review). No blanket all-shape AOP claim.

## 1. One high star of variable excess: assign reused scalar forms

Genuine base vector dimensions a_i≥2, m≥3, N=∏a_i, S=Σ(a_i−1), a_max=max a_i, distributed deficit product Π(c). Mixed p<N radial marks, A≤p active; d actual last dimension, A=kd+H, 0<H<d, q=N−p=kS+σ, 1≤σ<S. Fix k≥2 for main theorem (k1 can use earlier near-boundary/σ1 methods and is not broadly asserted here).

Consider one selected high with k+v owners, v≥1, and Btot selected lows each with k owners. Their true residual dimensions at the last-basis specialization are
  κ_v=vS−σ (high relation), σ each low cokernel.
Put tmax=k+v−1 and T=k+v+Btot k. Assume Btot≥1 and
  B = max(σ, ceil(Btot σ/tmax)) ≤ S−1.
We will choose B distinct scalar form labels, each used by some low groups, with each low assigned exactly σ distinct labels, and each label used at most tmax lows. Simple cyclic allocation: order the B labels cyclically, distribute the Btot σ consecutive label positions into blocks of σ for the lows. Since B≥σ no low repeats a label; each label occurs at most ceil(Btot σ/B)≤tmax. Also B≤Btot σ, so all B labels used. Let I_j be the set of lows assigned label j, nonempty and of size≤tmax.

Let
  r0=max(k+v, k min(Btot,2tmax), k min(Btot,tmax)+1).
(The middle count is sufficient for any pairwise union of form-label low sets; the last +1 includes another owner/high and can also accommodate a generic extra pure tangent for the curve-boundary strict room.) Impose:
* actual generic base r0 affine tangent spaces independent;
* r0 S+T+1≤N (strict room for curve, can weaken +1 when B≤S−2);
* T≤N/a_max;
* either the distributed-deficit gate Π(σ+1)>T+k min(Btot,tmax) S, or the alternate coordinate base-locus gate of §7.

Then for generic actual marks, this star block from true high relation κ_v into the Btot true low cokernels admits rank min(κ_v,Btot σ) by actual independent last-axis motions of its high owners. No need κ_v≤k, κ_v≤σk, σ divides κ_v, or p>B.

## 2. Initial actual geometry with overlapping scalar systems

Choose the T distinct real owner marks of this high plus its selected low groups, quotient their genuine T independent pure radials R to W0 dimension N−T. By generic base tangent independence and pure completion, on simultaneous nonempty rank opens:
* high reduced spaces A_0,…,A_{k+v−1} are direct S-dimensional;
* each low C_l dim kS, and sums of C_l for every pairwise union I_j∪I_{j′} are direct;
* U_j:=sum_{l∈I_j} C_l is direct of dim k|I_j| S, and each U_j plus any high A_i or any individual reduced owner tangent of a low l∉I_j is direct.
Indeed the relevant genuine owner numbers are ≤r0 (for each assertion the initial tangent owners are disjoint, as one adds an owner outside the low membership), then add all remaining T radials independently by actual pure spanning and room. All labeled subset rank opens intersect in the generic physical product. If needed also require full initial tangent rank lifted with one further generic pure tangent, allowed by the strict room in §1.

Define B separate linear systems F_j=U_j^ann in W0^*, viewed as true multilinear forms on V. Each dim D_j=N−T−k|I_j| S, and each F_j restricts onto every high individual dual A_i^* and onto each individual owner dual of every low outside I_j, by true directness. Choose ONE form f_j∈F_j independently for each label. Require combined F_all=(f_1,…,f_B) restrict onto C^B on each high A_i, possible since B≤S−1 and each restriction onto. For each low l require the B−σ forms not assigned to l jointly restrict with rank B−σ on C_l; this is possible already on any one individual owner of that low since every corresponding F_j restriction onto its dual. Its own σ assigned forms all vanish on C_l by definition. These finitely many nonempty rank opens meet on the irreducible product of systems. In particular all B global forms are independent.

## 3. Exact base strata for the overlapping systems

Let Z_j⊂X be the projective base locus of F_j. Since its annihilator in V is inverse image of U_j, the product gate of §1 and distributed span lemma imply codim Z_j≥σ+2 (or use §7). For any family of form indices J, 
  ∩_{j∈J} U_j = sum_{l∈∩_{j∈J}I_j} C_l.
Proof: any two memberships have direct reduced sum over their union by §2, hence their intersections are exactly the sum over common labels. Induct over J: the current intersection is sum over a subset of the first membership, whose union with next membership is contained in their original pairwise union, still direct. This uses actual directness only of pairwise unions, not independence of all low groups. If |J|>σ, no low belongs to all memberships, because each low assigned exactly σ labels. Thus such base-locus intersection lies in X∩P(R), which is finite generically by T≤N/a_max and the actual coordinate sum-residue code proof of AOP-LowK-StratifiedMultiSystem-Section-BundledCokerMotion.md §2. Explicitly the code sum indices modulo a_max equal zero has N/a_max coordinate tuples, no two differ on one factor; choose T, their coordinate span contains only singleton supports among pure products. Proper incidence semicontinuity yields generic zero-dimensional intersection; separate nonempty opens intersect.

Stratify X by exact set J of base systems containing each point. For nonempty |J|≤σ, codim stratum≥σ+2≥|J|+2. For |J|>σ, dim≤0. Choose one form from each system. On a stratum J, B−|J| independent scalar evaluation constraints on the product parameter space (one per system outside J). Generic fiber over a tuple of forms therefore has dimension ≤dim stratum−(B−|J|), empty for negative bound, by incidence dimension/generic fibers. If B≤S−2, all nonempty strata give dim≤S−B−2; empty J incidence vector bundle smooth, dominates parameter space because any B hyperplanes meet X dim≥S−B greater than other strata. Thus generic full intersection normal integral (proper regular-sequence lci CM, regular codim1, connected by Koszul); its actual pure products span ker F_all by twisted Koszul H^0 ideal computation, all exactly as earlier projective sources.

If B=S−1, apply the curve-boundary addendum's proof with ONE form per system (rather than σ per system): first choose B−1=S−2 forms. Singleton/multiple base strata of |J|≤σ have codim≥|J|+2, at most |J| of prior chosen systems absent evaluations; their generic dimension ≤0. Larger base strata finite. Hence prior generic surface integral normal. Designated final system F_j projection map generically immersive on X: use actual t_j k low tangent independence plus one further generic pure tangent and remaining T−t_jk genuine radials, total room ((t_j k+1)S+T+1≤N) by r0. The prior generic surface meets immersive outside-base open by incidence dimension bound on the proper nonimmersive locus (generic fiber ≤1 there). Restriction map image dimension2, mobile on surface with finite base locus, so classical Bertini irreducibility for morphism gives integral final curve. Primary Poonen–Slavov arXiv:2001.08672v3 Theorem 1.8 (full exact source in curve-boundary addendum). CM generically reduced and irreducible outside finite base gives reduced integral curve. Koszul length B<S yields exact true pure span ker F_all. Intersect all generic form tuples with the restriction-rank opens of §2 as usual. No B=S claim.

## 4. Free true star rank via reused scalar forms

Choose p−κ_v−T=N−(k+v)S−T actual pure Y points successively projecting until W_pen=⊕ high A_i, preserving high and all low injections. Since F_all|Ai onto, high joint kernel dimension (k+v)S−B. Each low C_l∩ker F_all dimension kS−(B−σ), by the non-own rank condition. Before penultimate, current kerF_all dimension exceeds high kernel dimension; avoid high/low intersections and zero projection, using irreducibility and actual pure span of Y.

At W_pen define true component map
  Ψ:ker F_all→Mat_{B×tmax}, v=Σ_i v_i ↦ (F_all(v_0),…,F_all(v_{tmax−1})),
where final high owner component omitted by negative sum. This is onto by independent selections in each high A_i. The true Y images span its domain.

For each chosen low l independently pick a generic coefficient row λ_l∈C^tmax with rows full-spark (any ≤tmax are independent), e.g. Vandermonde distinct scalars or finite rank opens. Move the high owner last coordinates toward that low coordinate with those coefficients, omit final high owner with coefficient zero. Low output rows are its assigned forms f_j. In combined abstract evaluations of a single relation v, output row for (l,j) is the scalar product of λ_l with the j-th row of Ψ(v). Since each label j is assigned to at most tmax lows, the corresponding coefficient rows λ_l are independent in C^tmax. Distinct j use separate matrix rows. Thus the *whole output map* from ker F_all onto C^{Btot σ} (one σ-output per low) is a surjective linear map. This accounts for physical coefficients shared across all σ output rows of a low; we do NOT assign separate coefficients per form and low, and do not assume independent physical entries.

Choose the last κ_v actual pure Y points with independent projected output images for the first min(κ_v,Btotσ) points, using the true spanning onto map into outputs, and if there are more choose independent relation points without that extra output requirement. At every step j<κ_v keep K independent and disjoint each C_l and A_i by avoiding
  (C_l∩ker F_all)+span(previous), dim≤kS−B+σ+j,
  (A_i∩ker F_all)+span(previous), dim≤S−B+j.
Both strictly smaller than domain (k+v)S−B: first difference κ_v−j>0, second difference (k+v−1)S−j>0 since j<κ_v=vS−σ and k≥1. Intersect finitely many proper open avoidances on irreducible Y. Therefore final K dimension κ_v, Q=W_pen/K actual dimension q, high relation exactly K, individuals A_i inject, every C_l inject. Its assigned σ forms are independent (all global B independent) and annihilate C_l and all pure marks, so form the actual low dual coker basis. Two lows may share some (or all) form basis rows, as intended, but distinct last coordinates correspond to independent low output summands. Genuine physical fixed λ rows now give high-to-selected-low transfer map of rank min(κ_v,Btotσ), exactly the selected output rank. Literal nonzero rank minor yields a nonempty open in unrestricted physical pure mark product; finite all required stars meet. No fake generically independent matrix entries.

## 5. All remainders via high excess grouped by the divisor period

Return actual H total excess owners. Let g=gcd(S,σ), v0=σ/g. Use floor(H/v0) high groups of k+v0 owners, and if H mod v0=r>0 one further high group k+r. All others are low k. The number H′=ceil(H/v0)≤H<d, so L′=d−H′ positive. Total active remains A=kd+H. All high relations except possibly the final residual have κ_v0=v0 S−σ divisible by σ. If residual group occurs its κ_r=rS−σ.

Suppose for every present high excess v and every star size 1≤Btot≤min(L′,ceil(κ_v/σ)) needed below the geometric gates §§1–4 hold. Then the true physical transfer is maximal, both signs:
* If column-full desired (Σ_h κ_h≤L′σ), allocate to each high exactly ceil(κ_h/σ) distinct low groups. These demands sum to ceil((Σ_hκ_h)/σ), since all but possibly one summand κ_h/σ are integers. Hence enough lows. Each high star injective, targets disjoint, set all other block motions zero. Full column.
* If row-full desired (Σ_h κ_h≥L′σ), assign each high at most floor(κ_h/σ) lows (possibly zero), covering all L′ lows. These capacities sum to floor((Σ_hκ_h)/σ)≥L′, again all but possibly one integral. Each used star onto its assigned distinct rows, others harmless, full row.
At true basis specialization high/low ranks as earlier, maximal transfer yields actual Schur gain with all marks nonzero; radial fibers fixed, final expected rank min(Nd,pd+AS).

The condition B≤S−1 is automatic for these star sizes at k≥2. Indeed v≤v0≤σ≤S−1, Btot σ≤vS−1, since Btot≤ceil((vS−σ)/σ)=ceil(vS/σ)−1. And (vS−1)/(k+v−1)≤S−1 is equivalent to v−1≤(S−1)(k−1), true. Thus B=max(σ,ceil(Btotσ/tmax))≤S−1. Curve boundary treatment is necessary in some cases. This is the actual all-remainder arithmetic; no loss from fractional stars and no requirement p>B, k≥σ, k≥κ, or σ divides original S.

## 6. Uniform easy-to-check broad ordinary numerical gate (not all shapes)

One may test the geometry for each actual critical rank p with k=floor(p/d), σ=N−p−kS; if σ outside 1..S−1, ordinary sign-compatible basis grouping works under actual base k+1 independence. For inside and H>0, k≥2, let v*=σ/g, t*=k+v*−1, Btot*=ceil((v*S−σ)/σ)=S/g−1, T*=k+v*+k Btot*=(kS+σ)/g, and r*=max(k+v*, k min(Btot*,2t*), k min(Btot*,t*)+1). These dominate every required star's T,r0, and t assignment multiplicity bounds. Sufficient uniform geometric gates for both signs at this p:
  actual r* affine base tangent independence,
  r*S+T*+1≤N,   T*≤N/a_max,
  Π(σ+1)>T*+k min(Btot*,t*) S   (or §7's code bound).
Where desired, actual r* independence can be verified by primary BC Corollary 3.5, r*≤N/(S+1)−(S+1). All quantities literal from factor dimensions and that true critical integer; no sweeping individual matrices. For ordinary both criticals test their actual k,σ gates and use grouped proof for either high-k rank where applicable. This covers a broad changing-aspect and low-k region, but not σ so close to S that base loci dimension prevents section gates, nor arbitrary r* vs base ranks.

## 7. Alternative actual coordinate-star base-locus dimension gate

There is a useful weaker explicit alternative to Π(σ+1)>T+tmax kS for each F_j, even when σ relatively large. It suffices to exhibit a coordinate code of at least K=k|I_j| centers in the full base grid with mutual Hamming distance≥3. Then choose those K low tangent owner labels as its coordinate products. Their full affine tangent coordinate stars are pairwise disjoint. Choose the other T−K pure radials as distinct coordinate cells outside those stars, possible because their combined dimension K S+T≤N by room. Thus U_j inverse image in V at this actual specialization is coordinate support union of K full stars and T−K singleton cells. This is a nonempty initial-tuple rank witness; need not also satisfy other pair rank opens at this specialization, as finite generic opens meet.

Any pure product in this coordinate span has support a Cartesian rectangle with factor support sizes r_i≥1. For any two factor axes i,j, fix all other indices in their rectangle. In this 2D slice, at most one low star center can have all the other coordinates fixed as chosen (else two centers differ in at most those two coordinates, contrary distance≥3). That star covers at most r_i+r_j−1 slice cells. Every other center whose star meets the slice has exactly one outside fixed-coordinate mismatch, and its star then meets the slice in at most one cell (only change that outside coordinate to enter). Other centers contribute none. Each of the T−K extra radial singleton cells contributes at most one. Since the whole rectangle lies in support,
  r_i r_j≤r_i+r_j−1+T, hence (r_i−1)(r_j−1)≤T.
The largest r_i−1≤a_max−1, and every other ≤ceil√T: two values both greater than √T would violate their product bound. Thus rectangle dimension Σ(r_i−1)≤a_max−1+(m−1)ceil√T. The projective pure base locus is the finite union over all allowed Cartesian supports of their closed sub-Segres (all support rectangles in coordinate support), so its dimension at most that bound. Proper incidence fiber upper semicontinuity on true U_j-rank chart gives the same or smaller generically, and finite intersections with other initial tuple opens are legal.

Hence it suffices for each actual form-system size K to have such a code and
  S−(a_max−1)−(m−1)ceil√T ≥ σ+2.
One explicit code when a_min large: choose q0 a power of two≤a_min with q0≥m. Use first q0 coordinate indices on each factor labeled by GF(q0); choose distinct scalars λ_i and all tuples satisfying Σ x_i=Σ λ_i x_i=0. Independent two parity checks, cardinality q0^{m−2}; any nonzero difference of weight≤2 impossible since λ_i distinct. Thus enough whenever K≤q0^{m−2}. For uniform gate §6 it suffices k min(Btot*,t*)≤q0^{m−2} and S−a_max+1−(m−1)ceil√T*≥σ+2. This alternative is not needed when original Π gate holds and may fail for small a_min; it is a real coordinate witness, not random diagonal calculations.

For example for fixed low k≥2 and fixed aspect ratios with at least four large scaled BASE factors, N=Θ(n^m), S=Θ(n), a_max=Θ(n), T*=O(n), r*=O(n); BC directness, strict room, T*≤N/a_max, code capacity q0^{m−2}≫n hold eventually. Then this actual alternate gate covers every literal residue σ up to S−a_max−O(√S) at that k, not just fixed σ or divisible cases. This is an ordinary interval-shaped conditional scope, using actual critical ranks as in §6, not a selected d rounding family. The top range where σ approaches S and tangent-base rulings force base locus dimension large is left unresolved, except via independent high-k/no-width, previous near-boundary, or other exact results.

All arguments here concern genuine projective sections, actual pure marks, actual last vectors and motion coefficients. No global AOP claim; the curve boundary uses its own stated strict geometric proof and dependence.

## Addendum: distance-three greedy code for arbitrary mixed dimensions
In §7 the finite-field q0 alphabet code is optional. In the full mixed coordinate grid, a Hamming ball of radius two about any center has exactly
  B2=1+S+Σ_{i<j}(a_i−1)(a_j−1)
points, independent of center. Choose a center, remove its radius≤2 ball from the remaining vertices, and repeat until exhausted. Each step removes at most B2 vertices, yielding at least ceil(N/B2) centers with mutual distance≥3. This is a genuine finite combinatorial proof even for arbitrary binary/small axes and arbitrary factor count, with no finite-field alphabet or minimum dimension condition. Thus §7's code-capacity premise also holds whenever K≤ceil(N/B2) (or under the uniform gate k min(Btot*,t*)≤ceil(N/B2)). The remainder of the coordinate tangent-star base-locus witness and exact rectangle dimension bound is identical. Use the stronger of this elementary greedy capacity and any established explicit code capacity.
