# General L=n pseudo-spare via active pole collision; width-L continuous upper complements

30 December 2026 JST. Exact generalization of the n=3 three-pole collision source, with the already accepted all-width bridge reduction and full independent actual raw stack. No claim for n=2, and independent check of pseudo-spare chart required.

## 1. General exact finite theorem

Fix arbitrary integer n≥3, A≥3, n≤a−2, and use all usual actual physical polynomial chart dimensions and finite low/label gates of the cyclic literal theorem, with the improved path-prefix t≥P,d=A−2≥1 (the path-prefix Hall proof is independent of L). Let L=n, choose L distinct nonzero poles off all physical nodes, use free actual polynomial N of degree≤n−1. Require raw independent stack
    (L−1)K≤A f
as in the verified paired-poly scalar/quotient theorem with L poles. Put z_A=ceil(hw/E), e_A=z_A E−hw,t=z−z_A. Require
    h≤z_A−1, E≤w,
    h²+z_A²≤L h z_A,
    h²+(z_A−1)²≤L h (z_A−1),
    E²+w²≤L E w,
and the same low/label/positive dimensions gates (z_A≤z,t≥P, E≥(n+1)P,z>ceil((n−1)/(d+1))). Then actual generic tangent rank is expected min(abc,r(a+b+c−2)). This is a full-stack theorem, not a general L-linked raw relation relaxation; L=3 can additionally use the previously proved near-half structured relation regimes.

The exact primary arbitrary-width rank theorem is already pinned and audited in `AOP-2-PairedPolynomial-LiteralGrassmann-AllPoleCounts-ContinuousIntervals.md` §1: Gesmundo, Lysikov, Steffan, *Quantum max-flow in the bridge graph*, arXiv:2212.09794 Proposition 3.18 reduces every integer L≥3 and sorted ratio pairs≤β_L=(L+sqrt(L²−4))/2 to the width-three result. The later pinned theorem at the-omega-institute/trureturing commit f5a925080b2b5ea21072ebddf2b08b5323cb09dc proves that exact premise. The two displayed cone pairs therefore give actual rank h w on z_A active columns and full column rank for z_A−1 by separate rank opens on common L left/right maps. No new local Lean checker claim.

## 2. Exact general pseudo-spare, retaining n−1 degree

Identical to `AOP-2-ThreePole-CollidingActiveChannel-PseudoSpare-N3-FullNearHalf.md` §§2–4, with these substitutions, all explicitly legal:
- Use L poles and degree L−1=n−1 Lagrange polys ℓ_l. Active left N coefficients
    N_Hj(u)=Σ_l B'_l,Hj P_j(ζ_l) P_H(ζ_l) ℓ_l(u)
give exact arbitrary normalized moment B'_l maps by genuine high reciprocal formula. Since L=n every coefficient fits, but no independent degree L=N spare.
- Set actual physical Q pole weights q_l=ξ^-1 for l<L, q_L=η; on active columns B'_l=ξ B_l for l<L and B'_L=η^-1 B_L. Their combined W_A exactly fixed. On inactive columns only B'_L nonzero, freely chosen bounded (for fixed δ) to match later desired literal scalar; inactive W_I=Oη. Choose all last-active B_{L,H,last} nonzero, intersect width-L active rank opens. Common GL(R) still sets active final projection U_A. Exact moment-kernel parametrization G_A−σ W_I G_I for fixed right inverse, as before.
- Replace ℓ_3 by ℓ_L, ζ3 by ζ_L in monic collision source:
    p_j(u)=ℓ_L(u)+c_j u^{u_j+1}+δ u^n,
    P_j=p_j/lc(p_j), 0≤u_j≤n−1.
Now ℓ_L degree n−1 so for u_j<n−1 lc(p_j)=δ, otherwise c_j+δ. Choose c_j so the true monic eval P_j(ζ_L)=η on last active, η² on earlier active; solve same linear equations (ℓ_L(ζ_L)=1). For fixed δ, at η→0 c_j finite nonzero generically, at δ→0 its limit nonzero. At high formal s=0:
    [ℓ_L(0) P_j(u)/P_j(0)−ℓ_L(u)]/u
        = c_j u^{u_j}+δ u^{n−1}.
Hence active channel L literal prefactor η^-1 B_{L,Hj} P_j(ζ_L)P_H(ζ_L) tends zero for earlier actives, bounded nonzero monomial for last active. Other active channels l<L literal prefactors ξ B_l P_j(ζ_l)P_H(ζ_l) tend zero if ξ chosen sufficiently small relative to finite η,δ data; their actual moment unaffected. No assumption that nonmonic leading coefficients vanish usefully; true pole eval explicitly tuned.
- For inactive choose p_j=ℓ_L+c u^{u_j+1}+δ u^n, fixed nonzero c avoiding 1+c ζ_L^{u_j+1}=0, normalize B'_L to cancel scalar c P_j(ζ_L)P_H(ζ_L) and provide independent actual B^*_{Hj}. At fixed δ these are finite independent of η, so inactive moments vanish and literal monomial limit exact. Active corrections Oη under fixed σ have bounded literal coefficients, hence no surviving collateral. This is the same exact pseudo-spare limiting block R^t⊕U_A; only one active column coefficient fixed nonzero per target, enough for Hall minor (all other permutation monomials unique in shared independent inactive B^*).
- All normalized formula denominators at high s→0 nonzero after using p_j ratios; finite physical source collisions avoided by perturbing roots to generic distinct off all poles. Moment P_j(ζ_l) denominators canceled symbolically in actual normalized coefficient definition. Full raw independent stack dominance allows generic M and scalar X jointly, so this nonzero specialized high rank witness lifts after releasing all coalescences, retaining low reserve rank opens and exact physical limiting conormal. Scaling q_l arbitrary allowed by actual arbitrary-Q formula. No assertion actual determinant rank at singular collision limit.

Use improved path-prefix Hall `AOP-2-CyclicLiteral-PathPrefixHall-D1-And-SmallReserve-ContinuousExtension.md` for d≥1,t≥P, or older cyclic Hall when its stronger gates met. This proves exact finite theorem. For 3≤L<n, genuine spare polynomial degree L remains simpler, as per other lane's multi-L extension; no duplication.

## 3. A=3,n=4 and general interval overlap

Fix A=3,n=4,a=7. For any compact λ in [β3,β4) (endpoints treated with strict widths locally: one may include β3 since width4 cone strictly), at either actual critical rank α=1/(1+λ)∈((3−sqrt3)/6,1/(1+β3)] and all sufficiently large integer b,c, the above finite theorem L=4 satisfies:
- (L−1)K≤A f eventually by strict limit 3<3(λ−1) since λ≥β3>2.
- z_A/h and (z_A−1)/h→λ and w/E→λ, strict <β4, >1, gives exact width4 moment gates; E,z grow, label/low gates.
- t/P≥1 eventually by exact universal bound from cyclic source
    t/P ≥ (n+1)(A−α)/(n+α)−a/[α(n+α)(a−2)]−1/(a−2)−o(1).
At n4,A3 require its constant >1. Multiply by n+α and subtract n+α: equivalent
    11−6α−7/(5α)−(4+α)/5>0.
Concave in α on [ (3−sqrt3)/6, 1/2 ], endpoint values 29/10−11sqrt3/30>0 and 43/10>0. Uniform strict margin. Thus t≥P and d=1 allowed via path proof.

The lower near-half compact λ∈(1,β3) is supplied by linked-raw+path genuine spare theorem n4,A3, pending its independent audit. Upper typed donor theorem (direct full base) `AOP-2-GeneralLeftDensity-LowChunks-TypedAndRadoMultibase-NoHalfAxisGate.md` §§1–2 applies for k_*=ceil((d+n)/(d+1))=ceil(5/2)=3, p=3, and arbitrary k≥k_*; its adjacent intervals cover λ>3+1/β3 with stack strict A=3. Since 3+1/β3≈3.382 < β4≈3.732, this gives overlap, hence all compact λ>1 for A3,n4 from exact stated DAG (no denominator restriction). In fact that previous note's stronger below-seam and seam/pure-row §4 may already yield λ>max(k+1/β3,1+(k+2)/A)=2+1/β3 for k=k_*−1=2; then lower near-half and that upper overlap directly. We retain the new pseudo-spare width4 as an independent simpler bridge based on full raw stack and no special Rado quotient; it is useful even if the earlier stronger coverage is consumed. Do not present redundant ranges as new if fully dispatched by previously accepted source.

For n≥5,A≥3, other lane's L<n genuine spare extension with the path Hall should fill the middle up to β_(n−1) and overlap upper typed base λ>k_*+1/β3 for k_*=1+ceil((n−1)/(A−1)); precise inequalities in that lane's immutable source. For n=3,A≥4 or n=4,A≥4 upper typed k_*≤2 starts at 2+1/β3<β3, so upper/lower overlap with accepted near-half extension. n=A=3 is previously independently closed min6. Thus the broad direction is all compact noninteger density intervals under n,A≥3; do not claim half density exact, integer seams, or widths failing thresholds. n≤2 remains distinct (N degree1 cannot fit three independent arbitrary moment values). No H3 Lean.
