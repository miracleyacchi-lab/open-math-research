# Low-P scalar-overlap S=0 lower: actual mixed modes with exclusive/single whole-cell flow

This is an exact conditional lower theorem, extending the independent high-P affine S0 construction to low-P true row-observability rather than arbitrary row duals. Let W genuine physical product core, projective C+1, ambient P+Q≥2C+2, C≥4, 3≤P≤C,Q≥C+2. Actual fixed positive affine offsets l,m with r=Pa−l=Qb−m. Write l=uQ+H,m=vP+L, u+v=C−1, H,L>0, HP+LQ=PQ, 0≤u≤P−2, v≥C+1−P. This is actual strict lower room Δ=lm(P+Q)/(PQ)>0 exactly. All high graph counts, private scalar half-edge pairing, and local one-hole square solve follow exact cp0573+0582. New hypothesis is literal finite actual LL slot allocation; high-P arbitrary active-coordinate tests NOT inherited.

## 1. Capacity gate and explicit whole-cell allocation

For each of Qu baseline lowrows choose number x_i∈[0,P−1] of its incidences LL-mode; extra H lowrows x_i=0. Analogously y_j∈[0,Q−1] for each Pv baseline lowcols, extra L zero. Let x*=Σx_i,y*=Σy_j. Require
    x*+y* ≥ T = (L/P)(P−1)l+(H/Q)(Q−1)m.      (1)
This is exact private highhub capacity gate from cp0573, no rounding until actual integers.

LL row side needs each of P−1 mixed source incidence capacities v (ordinary-mode baseline or extra lowhub) or v+1 (LL-mode baseline), exactly x_i larger. Column side similarly u or u+1. Require allocation of all these source slots to LL cells (actual row or col), at most2 per cell, each source contributes exclusively assigned pairs (2 to one cell) and ≤one singleton, as true low-P conditional mixed rank. This replaces high-P unrestricted coordinate slot allocations.

A simple wholly arithmetic sufficient gate:
    A_i=ceil(((P−1)v+x_i)/2), B_j=ceil(((Q−1)u+y_j)/2).
    A_i≤m, B_j≤l, for all subsets I of lowrows,
    Σ_{i∈I} A_i ≤ Σ_j min(|I|,l−B_j).                (2)
Indeed choose distinct LL cells assigned to each row orientation (one whole cell capacity per pair or singleton) with each lowrow A_i cells, column counts≤l−B_j using integer bipartite matching/flow. For each col choose B_j of its unused cells. In a vertex's assigned cells place each source's floor(k/2) pairs in distinct cells, then pair singleton residues from different sources (at most one each) in remaining cells, any one leftover uses a whole cell for one singleton. Count exactly ceil(sum k/2). Every physical LL demand valid, no opponent sharing needed. All pair/single ranks apply, shared same lowrow/col forms handled by 0543.

Another easy scalar integer sufficient condition with no subset checks for u,v>0 (v≥1 as above): choose A,B≥0 integers satisfying
    A/m+B/l≤1,
    2A≥(P−1)v, 2B≥(Q−1)u,
    Qu min(P−1,2A−(P−1)v) + Pv min(Q−1,2B−(Q−1)u) ≥ T.   (3)
Choose every baseline x_i,y_j the respective displayed maxima, extras zero. Then A_i≤A,B_j≤B. For |I|≤l−B, RHS (2)≥m|I|; otherwise RHS≥m(l−B)≥lA≥Σ_{i∈I}A_i. So (1),(2) exact. This is finite 1D arithmetic test if choose A in [ceil((P−1)v/2),m] and largest B=floor(l(m−A)/m). For u=0 may still use (2), with x*=0.

No assertion automatic (2)/(3) feasibility on all true S0 parameters. They do provide actual conditional theorem; any later arithmetic result must prove it independently.

## 2. Physical hubs and ordinary HH scalar rank

Use exact cp0573 physical all-low hubs graph and cp0582 partial mode per-incidence extension. For each LL-mode baseline incidence opposite highhub half-edge ORDINARY, otherwise PRIVATE. High-high pairs one private one ordinary. Available total private capacities minus remaining high-high pairs = x*+y*−T≥0, distribute per vertex as exact prior. Each half-edge pair uses unique one-hole ordinary regular Q×P packet, same effective color. Each regular vertex touches at most one hub (low or high); no mixed-source HH sharing between opposite special neighbors. All true degree counts and affine compatibility exact, take sufficiently large widths in each compatible residue; no new LL occupied.

Ordinary HH baseline u row +v col tests rank C−1 by exact low-P observable theorem (row projection rank P−1, u≤P−2, column full dual). At lowhub baseline mixed source, own high tests u−1 or v−1; at extra mixed u or v. At ordinary-mode baseline includes additional own extra test. Actual low-P scalar hyperplane for FULL HH physical row/col, proper tested projection when dummy mixed via cp0539+0544, with u+v=C−1,v≥C+1−P. Hence all private prescribed coefficients exactly as cp0573 §4 realized on common actual affine-fiber chart (only regular endpoint adjacent to HIGH hub). At each one-hole packet ordinary scalar injection after removing one target follows actual prior forced-zero hyperplane lemma on full-support hyperplanes or proper projected marginal; affine translates preserve leading nonzero minor. Complete packets true square. Include ordinary-assigned highhub line and omitted target as prior with variable actual highhub own-side extra motion: at low-P row orientation fixed residual F has nonzero observable marginal, not arbitrary dual required, so its single coefficient arbitrary; col orientation full. Thus exact local HH-only block rank/injection unchanged from cp0582, private rows first, local ordinary square afterwards. At LL-mode mixed hole, ordinary+one highhub source square on all PQ scalar ordinary targets; at ordinary-mode/extra hole reserve one own mixed extra target (or occupied), ordinary square on PQ−1. Raw HH never outputs LL. HH baseline already zero on mixed OWN baseline high tests due actual effective missing colors; only ordinary mode own extra rows omitted, no false separation of all extra outputs.

## 3. Actual low-P mixed and LL replacement

At each lowrow baseline mixed incidence set h_R=u−1 if LL-mode, h_R=u if ordinary-mode (additional physical own extra group one fixed H pool), extra hub h_R=u; row residual dimensions v+1,v,v. At each lowcol h_C=v−1 if LL-mode, v otherwise, residual u+1,u. True gates 0≤h_R≤P−2, C−P≤h_C≤C−1: for u0 no baseline lowrow, remaining all h_R0; col v−1≥C−P follows v≥C+1−P. Shared high groups nested per lowhub (all baseline same private groups; optional single own extra group). Mixed test orientations and actual opposite LL own groups independent as prior. Apply cp0543 §1 nested unequal high profiles and §§2–5 actual mixed/LL exclusive/single lemma against the allocation above. All physical low pools distinct, all foreign HH labels disjoint between paired opposite sources because no R_sp×J_sp edge; same-side nested chart handled exactly. This gives mixed-source injection on their own high tests+all allocated LL rows. For ordinary-mode source the actual own extra functional together with baseline and assigned LL rank full, so its kernel has prescribed v/u LL residual and one distinguished own extra direction. LL-mode source has no constraint on extra output, exactly original arbitrary partial mode cp0582 §3.

Mixed parameters live only at regular endpoint incident to LOW hub and own lowhub motion groups. Private scalar affine constraints were only at regular endpoint of HIGH hub, disjoint. Hence actual mixed rank open and HH square rank opens meet. Ordinary-mode LL residual killed its one extra functional; LL-mode baseline may output into ordinary scalar row of its own packet. Apply exact cp0582 §4 correction: use that packet's true square HH inverse on all ordinary scalar targets to eliminate such output; these HH columns zero on all mixed OWN baseline, PRIVATE, LL, and other packet targets, so LL rank unchanged. Distinguished own extra columns then pivot reserved rows; further LL columns inject. No claim mixed scalar lowhub hyperplane or arbitrary hidden projection. Thus true full first-order transfer injection and actual lower expected rank.

## 4. Immutable dependencies and scope

- cp0573 d3816a36f0b6544920f0a310079ea107a9117d86 AOP-Certificate-IntegerDensity-SZero-AllLowHubs-PrivateIsolation-ActualLLFlowLower.md (actual graph/capacity/one-hole forced-zero).
- cp0582 de497fe3d1f8373f1799f1b974d476f11f4190a9 AOP-Certificate-IntegerDensity-SZero-ArbitraryPartialMixedModes-LocalHHSquareElimination.md (partial LL modes and actual correction, high-P mixed rank replaced here).
- cp0539 AOP-TwoMacro-LowShortDegree-ActualScalarHyperplanes-HiddenKernel.md, cp0543 AOP-TwoMacro-LowShortDegree-MixedLL-ObservableCapacity-ConditionalRank.md, cp0544 AOP-TwoMacro-LowShortDegree-TreeAndOrdinaryHHGroupRank.md, exact readback ref 2c7f87d7a6909f2a3e1809b7159a1bd1b0ead93e.
All use original actual W factors, low-P gates explicit. No upper, no automatic numerical flow or hidden low-P c-sector closure.
