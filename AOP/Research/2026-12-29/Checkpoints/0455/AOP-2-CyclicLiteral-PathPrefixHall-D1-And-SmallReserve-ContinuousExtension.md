# Path-prefix matching for the cyclic actual literal rows, including d=1 and t≥P

30 December 2026 JST. New exact Hall improvement; no proof of unrelated tangent formats. Combined with prior cyclic/structured raw/pseudo-spare sources it removes d≥2 (A≥4) and yields full near-half compact interval for n,A≥3 with a≥7. The linked-raw and pseudo-spare proofs are separate new dependencies pending independent audit; audit this combinatorial argument independently.

## 1. Input as in actual cyclic literal theorem

Use exact same actual cyclic Fourier literal matrix construction of `AOP-2-ArbitraryA-ThreeMomentSpareLiteral-CyclicPacking-ContinuousNearHalf.md`. P=n+d, d=A−2. There are t ordinary donors with full E input coordinates and one possible active donor with prescribed e_A time-coordinate subspace, e_A∈[0,E). There are L_h=h(n+1) high labels whose exponents are q_l=floor(lE/L_h) mod E. A literal row at high label q and degree k∈[0,P−1] is assigned time i=q−k mod E. Same target H labels separated cyclically by ≥P because E≥(n+1)P and label assignment H+p h. Thus all rows at each time have DISTINCT target H. A donor j with monomial J=u^{u_j}, 0≤u_j≤n−1, has literal entries at degrees [u_j,u_j+d], all nonzero multiples of its actual shared scalar B^*_{Hj} (or active fixed coefficient). We replace the designated-vertex intervals with designated EDGES. This works even d=1, since for any edge j with vertices j,j+1 (0≤j≤P−2), an allowed start u∈[0,n−1] containing it exists: max(0,j+1−d)≤min(j,n−1). Give every donor such an edge, and restrict matching to its two endpoints. If d>1 other entries remain allowed (unused in the matching); no cancellation of matching monomial since inactive scalar entries still uniquely indexed at fixed time.

Require now only t≥P and d≥1. Row count total hF=L_h P, base total tE, active e_A. Let β=L_h/E, Θ=β P. Actual row multiplicities at time i form the path vertex sequence with prefix sums
    S_i(ℓ)=number of high labels in cyclic interval [i,i+ℓ),  0≤ℓ≤P.
By the mechanical starts, S_i(ℓ)=ceil(β(i+ℓ))−ceil(β i), extended cyclically. Equivalently for each i, all these finite prefixes have simultaneous representation
    S_i(ℓ)=floor(βℓ+θ_i),  θ_i∈[0,1).
To see this, write ceil(x)=floor(x−ε)+1 for the finitely many relevant real arguments, choosing common positive sufficiently small ε preserving every noninteger floor; then θ_i=frac(β i−ε). This also covers exact ties and wrap (extend q_l periodically). Thus any consecutive interval of length ℓ has floor or ceil βℓ labels (all previous exact balance facts retained).

The desired rank of each time matrix can be witnessed by matching its required rows or columns to the donor edges at their endpoints. We will choose one GLOBAL ordinary edge multiset (capacities d_j), and the possible active donor at the FIRST edge j=0, independent of time. No separate physical donor monomials per time.

## 2. Path matching exact when time counts t or t+1

First consider any rate β≥1 with βP=t+δ, 0≤δ<1, and arbitrary chosen rotation phases θ_i. Let effective active flag
    a_i=1 iff δ+θ_i≥1,
so row total S_i(P)=t+a_i. (If δ=0 all a_i=0.) Designate the one possible active edge (0,1), and consider the adjusted prefixes for 1≤ℓ≤P
    S_i(ℓ)−a_i=floor(βℓ+θ_i−a_i).
The shifted phases θ_i−a_i all belong to the SINGLE half-open interval [−δ,1−δ) of length one. Thus for any ℓ, adjusted prefixes across times differ by at most one. Since β≥1, also
    max_i [S_i(ℓ)−a_i] ≤ min_i [S_i(ℓ+1)−a_i].
These statements hold also if the phases range over all real θ∈[0,1) rather than a finite set (integer minima/maxima exist). They follow directly by adding ≥1 to the real floor argument and comparing phase difference <1.

For ordinary edges j=0,...,P−2, choose cumulative capacities C_j:
    C_j=max_i[S_i(j+1)−a_i] for 0≤j≤P−3,
    C_{P−2}=t,
    C_{−1}=0.
They are nonnegative and nondecreasing: adjusted first prefix≥0 since β≥1 and a_i≤1, and the last adjusted total always t. Define d_j=C_j−C_{j−1} ordinary donor multiplicities, total t. Extra effective active column at edge0 adds a_i to that edge's capacity. The prefix vertex demand for the first ℓ vertices (1≤ℓ≤P−1) can use all edges j≤ℓ−2 and receive some of edge ℓ−1, but MUST contain all donors on those earlier edges. Hence its exact feasibility bounds are
    C_{ℓ−2} + (a_i if ℓ≥2 else 0) ≤ S_i(ℓ)
        ≤ C_{ℓ−1}+a_i.
These follow from our max choice, adjacent inequality, and endpoint conventions; for ℓ=1 lower bound just 0 and for ℓ=P−1 upper follows total. Conversely these inequalities give an actual integer matching of ALL row copies with ALL present donor columns: for each edge j choose
    x_j=S_i(j+1)−C_{j−1}−a_i 1_{j≥1}
copies assigned to its left vertex; this lies between zero and d_j+a_i 1_{j=0}. Assign the rest to its right vertex. Prefix sums then match exactly by construction (final total t+a_i), giving each vertex its exact row count. No approximation or generic graph claim.

This creates one ordinary donor multiset working simultaneously for all rotation phases at rate β, with the effective active edge only in total-excess times. A variant with active always present and total t+1 integer uses exactly the same construction with δ=0, t replaced by t+1 in row formula, and a_i=1 fixed: adjusted phases θ_i−1∈[−1,0), total adjusted t, first adjusted prefix≥0, identical inequality/edge proof. Thus one ordinary t-donor multiset plus first active edge matches every rotation of rate (t+1)/P when that rate≥1.

## 3. Both actual signs, including surplus times

If row-full, Θ≤t+e_A/E<t+1. If Θ≥t, apply §2 to actual β, t,δ. The number of effective active times equals L_hP−tE≤e_A. Choose actual support S_A of size e_A containing every effective active time; match all real rows by ignoring any extra available active column at other times. If Θ<t, define synthetic rate β'=t/P≥1 and consider all phases θ∈[0,1) at that rate (no active). Section 2 gives one ordinary donor multiset matching all these synthetic balanced row patterns exactly. It also works for every actual time row pattern at β≤β' as a row-covering matching:

For every contiguous interval of vertex positions I of length ℓ, its actual label count is ≤ceil(βℓ)≤ceil(β'ℓ). There exists a synthetic rotation at rate β' attaining ceil(β'ℓ) rows on THAT interval (balance and choosing fractional phase before interval start), so its perfect matching implies the number of ordinary donors adjacent to I is at least this count. For an arbitrary subset of actual rows, take its occupied vertex positions and partition their neighboring edge sets into maximal contiguous components (if two edge intervals touch they may be merged). Each component is the full edge-neighborhood of the original vertices' spanned interval I: intervening gaps have size at most one missing position because otherwise edge sets not contiguous, and filling such gaps adds no new edge. It therefore has at least ceil(β' |I|) donor neighbors, enough for all actual subset rows in the span (even if not all present). Distinct components have disjoint donor sets. Hall follows. Ignore the actual active donor entirely in this row-full subcase. There is no claim actual row patterns are componentwise dominated by one synthetic pattern; interval Hall is the exact argument.

If column-full, Θ≥t+e_A/E≥t. If Θ<t+1 use §2 effective active flag, now there are at least e_A effective active times, choose actual S_A only from them. Match every actual donor column by taking full effective matching and ignoring effective active donors at nonselected times; all ordinary columns still matched. If Θ≥t+1 use synthetic rate β'=(t+1)/P≥1 with effective active always present, matched at every phase by variant in §2. To show actual column-covering matching, consider any subset of ordinary and (if present) active donor columns. Their edge positions can be grouped into maximal contiguous edge runs. Each run's adjacent vertex interval I has |I|=(#edge positions)+1. For every synthetic phase the run can be matched, so its column count is ≤minimum synthetic row count on I =floor(β'|I|), since some rotation attains the interval minimum. Actual row count on I≥floor(β|I|)≥floor(β'|I|). Different runs' vertex intervals are disjoint (runs separated by one or more absent edge positions). Sum proves Hall for every subset of actual columns, removing active if absent harmless. Again no independent per-time donor allocation.

Thus all signs achieve actual required matching with fixed donor edges and prescribed size e_A support. The edge multiplicities may depend on desired sign and actual integer parameters, as permitted for two separate critical rank witnesses, but not on time. In all cases β≥1 where the path construction uses actual β (Θ≥t≥P), and synthetic rates ≥1.

## 4. Convert Hall to true global literal rank

Choose each donor's monomial start u_j so its allowed interval contains its edge. The active U_A plane is supported on selected S_A in its shifted Fourier coordinates; shift formulas exactly as previous cyclic proof. At any time, different rows have distinct actual target H by the fixed cyclic spacing of group labels. Every nonzero matching entry has a fixed nonzero c coefficient times B^*_{Hj} for distinct row/column pair. Thus determinant term from matching cannot cancel with another permutation term: inactive B^* variables independent and unique row/column pairs at each time. If active coefficient is fixed nonzero as in n=3 pseudo-spare source, there is at most one such column per time and all other permutation variables uniquely determine its remaining row; same nonzero proof. Therefore all exact desired ranks simultaneously on one common nonempty Zariski open of the shared physical donor coefficients, since finite product of nonzero minors nonzero. Shared target B reused at other times okay. This proves literal max rank min(tE+e_A,hF) on the actual moment-kernel coordinates with d≥1,t≥P, replacing old d≥2,t≥3P (then t≥2P). All actual high normalized formulas/monomial witnesses, active projection, relation incidence and quotient realization unchanged, with n≥4 true polynomial spare or n=3 pseudo-spare as separately proved. No rank result solely from graph: physical Fourier separation and shared scalar entry proof essential.

## 5. Continuous arithmetic for n,A≥3, a≥7

For all previous moment finite gates and paired source/low chunk gates, n≥3 was already within accepted low geometry and A≥3 suffices. Uniformly at either exact critical rank on compact λ∈(1,β3), α=1/(1+λ)∈(α0,1/2), α0=(5−sqrt5)/10, same exact lower bound
    t/P ≥ (n+1)(A−α)/(n+α) −a/[α(n+α)(a−2)]−1/(a−2)−o(1)
holds. Its constant is >1 for all n,A≥3: it increases in A, so take A=3. Multiply by n+α and subtract n+α, obtaining
    2n+3−(n+2)α −(n+3)/[(n+1)α]−(n+α)/(n+1).
This is increasing n≥3: first difference 2−α, plus 2/[(n+1)(n+2)α], minus (1−α)/[(n+1)(n+2)], positive. At n=3 this is concave in α on the closed range [α0,1/2], endpoint values 15/8−9sqrt5/40>0 and 21/8>0 respectively. Thus t≥P eventually uniformly.

For A≥4, raw regime arithmetic as in existing linked-raw source and pseudo-spare addendum. For A=3 and n≥4 (a≥7), write L_h/E→(n+1)(3−α)/(n+α). In full independent stack case no high-factor degree gate. One-short regime K≤A f<2K needs ℓ_max≤2A−2=4; limit strictly <(n+1)3/n≤15/4<4, fine. For LINKED regime 0<A f<K, A f/K<1 and at large widths λ≤4/3+o(1), so α≥3/7−o(1). We have
    (n+1)(3−α)/(n+α)<3 iff α>3/(n+4),
and n≥4 gives 3/(n+4)≤3/8<3/7 with uniform strict margin. Therefore ℓ_max≤3=2A−3 as required in linked polynomial generator; no silent failure of three-point evaluation freedom. Reserve quotient dimensions in both regimes eventually follow f linear and A−2≥1, same exact gates. A f=K included in one-short case. The only n=A=3 possibility is a=6 already previously independently closed; no need to extrapolate linked arithmetic at its transition seam.

Therefore using n≥4 genuine spare or n=3 new pseudo-spare, plus the exact linked raw relation theorem and this improved path Hall, every fixed n,A≥3 with a≥7 has all actual ranks for every sufficiently large integer pair b,c in each fixed compact interval λ∈(1,β3). Threshold depends on a,n,compact interval only, no gcd/denominator. The exact half-density (λ=1), λ>β3 outside independently accepted previous bands, n≤2 or A≤2 still require other arguments. No universal statement beyond this union.

## 6. Provenance and acceptance boundary

Combinatorial improvement is self-contained from the actual cyclic literal row separation lemma. The underlying cyclic spare and strict raw one-short proofs already independent PASS. Full linked raw theorem including A f=K at `AOP-2-ThreePole-StructuredRawRelations-FullNearHalf-And-DeterminantSlotScalars.md` and pseudo-spare n3 at `AOP-2-ThreePole-CollidingActiveChannel-PseudoSpare-N3-FullNearHalf.md` require their own acceptance before using the final whole compact theorem. All exact physical low/high, normalized kernel and pinned width-three dependencies from those sources retained. No H3 Lean restart or proof claim for n≤2.
