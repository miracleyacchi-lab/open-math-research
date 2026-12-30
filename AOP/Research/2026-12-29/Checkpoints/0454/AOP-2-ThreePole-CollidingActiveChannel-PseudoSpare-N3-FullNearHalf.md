# Three-pole active-channel collision: true pseudo-spare literal transfer for n=3

30 December 2026 JST. New exact proof proposal, extends full near-half continuous interval to n=3,A≥4 without degree-three spare N. No H3 Lean. Independent audit of this new limiting chart and of the underlying linked raw relation source required.

## 1. Statement and dimensions

Take the exact finite gates of `AOP-2-ArbitraryA-ThreeMomentSpareLiteral-CyclicPacking-ContinuousNearHalf.md`, with these substitutions:
    n≥3, A≥4 (instead of n≥4),
    t≥2P (instead of 3P),
and the three alternative raw moment regime gates from `AOP-2-ThreePole-StructuredRawRelations-FullNearHalf-And-DeterminantSlotScalars.md` (full independent stack, generic one-short array with reserve quotient, or linked short+long constrained array). Here all n,A dependent dimensions are as defined there: d=A−2,P=n+d=a−2,F=(n+1)P,E=K−nP,w=c−K,z_A=ceil(hw/E),e_A=z_A E−hw,t=z−z_A. All other gates unchanged, including E≥(n+1)P,z>ceil((n−1)/(d+1)), and exact width-three moment ranks for active z_A and z_A−1. The actual generic tangent dimension then equals min(abc,r(a+b+c−2)). In particular for fixed a,n,A≥4 except now n may equal3, the previous near-half continuous theorem extends to all compact λ∈(1,β3) for α∈(0,1/2) and all sufficiently large integer b,c. We will verify the revised arithmetic. Focus n=3; n=2 not asserted, as independent three moment interpolation needs degree at least2.

Unlike the old spare proof, for n=3 the free actual left ordered-pair polynomial N has degree≤2, so there is no polynomial vanishing at ALL three moment poles except zero. We construct a physical multi-scale chart where the active moment channels use genuine near-pole-colliding source polynomials, inactive donor moments tend to zero with their literal channel finite, and the last active literal uses a single fixed matching column. No hidden extra independent N coefficients.

## 2. Actual moment normalization and two-scale pole weights

Fix distinct nonzero poles ζ1,ζ2,ζ3. Write ℓ_l(t) for their degree-two Lagrange basis polys (ℓ_l(ζ_m)=δ_lm). Let actual reciprocal physical Q vector use independent scalar weights:
    Q_i = sum_l q_l/(t_i−ζ_l).
By the already audited arbitrary-Q conormal formula, at high target H and low source j, the actual N_{Hj} of degree≤2 given by
    N_{Hj}(u)=sum_l B'_{l,Hj} P_j(ζ_l) P_H(ζ_l) ℓ_l(u)
produces moment sum_l q_l B'_{l,Hj} M_l G_j. Here P_j monic actual source degree n, P_H monic high target degree n+1, all nodes genuine distinct away from poles at finite parameters. B' are independently actual free-pair coefficients; no extra polynomial degree required. The literal J is exactly [N(s)P_j(u)/P_j(s)−N(u)]/(u−s), times actual scalar E columns as before.

These independent physical weights q_l can also absorb arbitrary rescaling of the actual M_l arising from the determinant-projective raw relation incidence: if M_l changes by scalar γ_l, simply replace q_l by q_l/γ_l, keeping every N and literal coefficient unchanged. This is legitimate because Qphys is arbitrary shared rational sum, not required to have unit weights. Thus the new combined rank-open witness is invariant under slot scaling even with literal N coupled to active moment B'. No need for independent arbitrary M scale beyond the previous incidence.

Split low groups into z_A active and t inactive. Choose constant moment coefficient matrices B_l active only, satisfying the two true width-three moment rank conditions for active W_A as before, and all entries B_{3,H,last} of the last active column nonzero (generic finite open). As before projection of ker W_A to its last source R coordinate injective, image U_A dimension e_A. Common GL(R) on all moment maps realizes its location as the desired coordinate plane in shifted Fourier coordinates; B_l remain unchanged. We need only some arbitrary generic M witness with desired open, subsequently lift through the actual raw incidence as in prior source.

Introduce two small nonzero parameters η,ξ. Set
    q_1=q_2=ξ^(-1), q_3=η.
On active groups use actual B'_1=ξ B_1,B'_2=ξ B_2,B'_3=η^(-1)B_3. Their moment map is exactly W_A for every parameter. On inactive groups use B'_1=B'_2=0 and independently adjustable B'_3 bounded for fixed generic physical nodes and source polynomials (to be specified). Their moment map is O(η) as η→0, at the chosen algebraic witness. The whole moment W is onto because W_A onto. Its kernel is parametrized by independent variables G_I∈R^t and G_A∈ker W_A via a fixed linear right inverse σ of W_A:
    physical active coordinates = G_A − σ(W_I G_I),
    inactive coordinates = G_I.
The active correction tends to zero as η→0. This formula is exact, not just first-order independence.

## 3. Normalized monic source collision producing the pseudo-spare

We need active literal coefficients bounded in the η,ξ limits, and all earlier active ones vanish in limit, last active giving a selected monomial multiplier. Monic normalization matters crucially: merely tending a NONMONIC source polynomial to ℓ_3 does not suffice (its pole eval may blow up). We explicitly set the actual MONIC eval P_j(ζ3) small.

Choose for each used donor a desired exponent u_j∈[0,n−1]. For active last donor and inactive donors these are the global designated-interval starts of the Hall packing (below), so may differ by donor but not target. Earlier active donors arbitrary u_j, e.g. n−1. Set a nonmonic candidate
    p_j(u)=ℓ_3(u)+c_j u^{u_j+1}+δ u^n,   P_j=p_j/lc(p_j),
with small nonzero δ. For u_j<n−1 its lc is δ (ℓ_3 degree 2<n for n≥3). For u_j=n−1 its lc is c_j+δ. For last active donor impose exactly P_j(ζ3)=η times a fixed chosen nonzero scalar (take 1); for earlier active impose exactly P_j(ζ3)=η². These equations determine c_j by elementary linear algebra:
- u_j<n−1, solve c_j ζ3^{u_j+1}=lc(p_j) η^ν−1−δ ζ3^n, ν=1 or2;
- u_j=n−1, put L=c_j+δ and solve 1+L ζ3^n=L η^ν, hence L=(η^ν−ζ3^n)^(-1), nonzero for η small.
At η→0 then δ→0, c_j has nonzero limit (for u_j=n−1 the same conclusion). P_j(s) ratio can be calculated using p_j(s), so at s=0, since p_j(0)=ℓ_3(0)≠0,
    [ℓ_3(0)P_j(u)/P_j(0)−ℓ_3(u)]/u
      = c_j u^{u_j}+δ u^{n−1}.
The exact literal contribution from channel3 on an active target pair is the scale
    η^(-1) B_{3,Hj} P_j(ζ3) P_H(ζ3)
times this polynomial. Thus earlier active channel3 goes to zero, last active has the finite desired monomial limit, with nonzero fixed factor c_j P_H(ζ3) B_{3,H,last}. Channels1,2 active have prefactor ξ B_{l,Hj} P_j(ζ_l)P_H(ζ_l) and literal divided polys rational in p_j(s) nonzero near s=0. For each fixed small δ and η, let ξ→0 (or choose ξ small relative to these finitely many coefficients); their literal coefficients vanish. We may choose ξ tending sufficiently fast to zero along η sequence. This is independent physical Q weight scaling, so moment W_A unaffected.

For inactive donor choose P_j via nonmonic p_j=ℓ_3+u(u^{u_j}+δ u^{n−1}) (perturb coefficient if its monic pole eval P_j(ζ3) vanishes). More explicitly pick a nonzero constant c such that 1+c ζ3^{u_j+1}≠0 and p_j=ℓ_3+c u^{u_j+1}+δ u^n, ensure actual degree n and nonzero P_j(ζ3) for all sufficiently small δ. Then choose B'_3,Hj to absorb the nonzero scalar factors c P_j(ζ3)P_H(ζ3) and supply arbitrary independent scalar B^*_{Hj} for literal multiplier. Its limit at s=0,δ→0 is exactly B^*_{Hj} u^{u_j}. For fixed δ the B'_3 are finite; they may depend on δ but do not diverge in η, so the inactive moments vanish Oη. The other channels zero. Thus all t inactive donors have the desired arbitrarily independently weighted literal monomial and no limiting moment contribution.

Earlier active literal vanish, last active bounded with desired monomial, so the exact active lift −σ(W_I G_I)=Oη in §2 introduces zero limiting literal collateral. This uses the same actual moment right inverse, not independently varied active input. The limiting literal block on moment kernel is exactly the cyclic source's block on R^t⊕U_A, except the single last-active donor coefficient at each target is a fixed nonzero scalar (already generic B3) rather than independent additional spare coefficient.

The monic source polys above can be perturbed arbitrarily slightly at each finite nested parameter so all their roots simple, disjoint across groups, and off all poles/high nodes. At the formal η→0 chart monic P_j(ζ3) vanishes (one source root collision with ζ3); at finite η it is nonzero and the actual normalization of moment B cancels all source-pole factors symbolically before taking limits. The final normalized high literal formulas contain no internal high-node difference denominators, also no division by P_j(ζ_l) after the above physical coefficient choice. High scalar labels may coalesce to s=0 in this normalized literal witness as previously; P_j(s) ratio uses p_j(s) nonzero near 0, P_H(ζ3) nonzero. The actual scalar raw-module realizations later use only generic DISTINCT low and high nodes, not the coalescent/collision tuple. All these are nested rational nonzero-minor limits: for fixed admissible δ choose a sufficiently small η and ξ to retain the leading minor, perturb all nodes, then release δ/high limit, or equivalently choose successive sufficiently small finite values in reverse limit order. No actual full-rank claim at any singular physical tuple. The moment rank is the normalized W_A throughout.

## 4. Cyclic Hall with fixed active coefficient and improved t≥2P

Use identical Fourier coordinate change and mechanical q label assignment as prior cyclic theorem. The inactive J monomial and last active J monomial yield separated time rows:
    at time i=q−k, degree k, coefficients B^*_{Hj} c_{k−u_j}
on donor j in interval [u_j,u_j+d], with fixed nonzero last-active coefficient B3_H,last times c factors. Choose U_A to be the required e_A-plane in shifted Fourier coordinates as before. Each time sees at most one label of each H, since E≥(n+1)P. Row count floor/ceil Θ=hF/E, allocate active times exactly same cardinality argument. Donor designated positions mechanical; each interval contains designated vertex and its existing immediate neighbors because d≥2.

The Hall arguments of prior source work already for t≥2P. For a proper expanded component of underlying span ℓ≤P−1:
- row-full: floor(t(ℓ+1)/P)≥ceil((t+1)ℓ/P), since real difference t/P−ℓ/P>1;
- column-full: floor(t(ℓ+1)/P)≥ceil(tℓ/P)+1, since real difference t/P≥2.
For full-range component, same exact counts and active allocation; if row-full component has t+1 rows, Θ>t, every degree position occupied (L_h/E>t/P≥2), hence active donor adjacent. Components and cyclic wrap as prior. Thus both exact Hall statements remain valid.

Each time's matching minor still nonzero even though active last coefficient is FIXED from B3, not arbitrary spare. If the matching includes the one active column, the entries in every other column are independent scalar variables B^*_{Hj} with row H distinct at that time. Two distinct permutation terms cannot have identical products of inactive variables: their assignments to inactive columns would then coincide, and the single remaining row for active column is also fixed. So a matching monomial coefficient is nonzero (its active entry known nonzero times c). If active not included it is the old argument. Finite common rank opens in the same inactive B^* coefficients give simultaneous full ranks across times, and fixed B3_H,last nonzero across H is enough. This is NOT a claim of active literal coefficient independence from W_A.

Consequently combined rank moment+literal = hw+min(hF,tE+e_A), exact sign identity and actual physical lift as prior theorem. The moment-only maps may be freely witnessed as generic M, then the actual scalar raw incidence (possibly constrained relation) realizes open rank conditions at generic nodes with high Fourier X. Because we can compensate independent slot scaling of actual M via q_l weights without changing N, the rank-open condition is saturated under the determinant-projective ambiguity. The prior low reserve scaling and quotient release apply unchanged. In full independent raw stack regime use that directly. In generic one-short or linked-short regime the raw relation sources apply for n=3 just as n≥4: they did not use n≥4 except spare literal and eventual ℓ arithmetic, now replaced. Exact finite ℓ gates retained.

## 5. New continuous interval arithmetic for n=3 and A≥4

For either actual critical r, same exact t/P lower bound from original:
    t/P ≥ (n+1)(A−α)/(n+α)
          −a/[α(n+α)(a−2)]−1/(a−2)−o(1).
For n≥4 old result >3. For n=3,A≥4, this expression increases with A, so choose A=4,a=7. To see its constant >2 multiply by 3+α:
    4(4−α)−7/(5α)−(3+α)/5−2(3+α)
      =10−6α−7/(5α)−(3+α)/5>0.
The latter is concave on [α0,1/2], α0=(5−sqrt5)/10. At α=1/2 equal 7/2>0; at α0 equal
    10−6α0−(7/5)( (5+sqrt5)/2 )−(3+α0)/5
    = 14/5 − (2/25) sqrt5 >0
(check directly by α0 simplification). In particular strict margin throughout. Thus t≥2P eventually uniformly. All other width-three and low finite size gates unchanged: λ∈(1,β3) strict compact, E,z linear. For linked-raw regime the ℓ bound requires ceil(L_h/E)≤2A−3. At n=3,
    L_h/E → 4(A−α)/(3+α).
For A≥5 this <4A/3≤2A−3. For A=4, maximum at α0 and 4(4−α0)/(3+α0)<5, since equivalently 1<9α0 (true α0>.27). Hence ℓ≤2A−3 eventually also A4. The linked incidence capacity gates (A−2)f≥3nP and (A−1)f≥3nP hold as f linear and A≥4. The all-short/one-short regime bound ≤2A−2 is weaker. Thus both critical ranks meet the exact finite theorem on every fixed compact λ interval (1,β3), n=3,A≥4, and every rank follows via monotonicity. This leaves n=2, n=1, A≤3 and exact half-density seam etc.; no blanket arbitrary min or all slopes.

## 6. Proof dependencies

Use the same exact actual paired scalar E / low chunk / high normalized polynomial / moment conormal formula and width-three pinned source as `AOP-2-ArbitraryA-ThreeMomentSpareLiteral-CyclicPacking-ContinuousNearHalf.md` (independent PASS). Physical arbitrary Q pole weights explicitly permitted by `AOP-2-ArbitraryFirstAxis-MixedDegree-GeneralQ-Actual-DividedDifference-HighTransfer.md` §4. The exact raw relation and reserve quotient steps are in `AOP-2-ThreePole-RawRelationDominance-ConstrainedHighFourier-And-NearHalfStackRelaxation.md` (independent PASS strict band) and `AOP-2-ThreePole-StructuredRawRelations-FullNearHalf-And-DeterminantSlotScalars.md` (new full linked theorem pending independent audit). The only new high transfer is the finite true N pseudo-spare coefficients and nested collision limits above, with active matching column not independently varied. Audit must verify these and the exact elementary arithmetic; no numerical scan.