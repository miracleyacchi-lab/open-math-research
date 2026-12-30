# Three-factor half limits with separated ratios: exact bounded offset floor synthesis (scope audit)

30 December 2026. This is an integration of independently reviewed actual lower-rank sources, with explicit inherited upper dependency. It does not prove an unrestricted all-a classification by itself, and no Lean or rank sweep is claimed.

## 1. Orient the half limit and retain exact signed counts

Fix a≥7, sorted physical widths b_sort≤c_sort tending infinity with c_sort/b_sort→R>2 and bounded by a−1. Suppose limiting density aR/(1+R) is a half-integer. Interchange the wide axes, writing b=c_sort,c=b_sort, so that
 r/b→n+1/2, r/c→A−1/2, n+A=a,
 ρ=(A−1/2)/(n+1/2)=R>2.
Here n≥1, A≥2n+2 (since A−1/2>2n+1); hence n≤A and A≥6 if n=1 and min a≥7. For literal lower critical mark count r=floor(abc/(a+b+c−2)), put P=a−2, g=nP, F=(n+1)P, h=r−nb, z=b−h, K=Ac−r, f=c−2K=2r−(2A−1)c, w=c−K, E=K−g. Let Δ=abc−r(a+b+c−2)∈[0,a+b+c−2). Exact
 zE−hw=hF+Δ,
 d0=z−h, d0 E=h(F+g+f)+Δ.
Both h/E→ρ and z/E→ρ. Opposite orientation free offset is f'=2r−(2n+1)b=−d0. If f bounded, d0 bounded by identity and Δ/E bounded. Treat finitely many fixed (f,d0) pairs; no silent continuation across moving signs.

## 2. Complete bounded f cases for n≥3

- f>0: exact actual true floor AOP-2-HalfDensity-AllPositiveBoundedF-TwoPole-BaselineDualStrata-ActualMissingIncidence-Candidate.md (18,467 B, independent PASS, archived0514/0515). Two raw linked poles with genuine degree-two spare and uniform low missing incidence. Scope n≥3,ρ>2, every fixed bounded positive f, exact Δ floor.
- f=0: AOP-2-HalfDensity-FZero-HeterogeneousLowReserve-Clustering-OnePole-Moment-ActualLiteral-Candidate.md, accepted prior root0478; finite planner applies here. Indeed D_h=ceil(hg/E)≥10 eventually, t=floor((hF+Δ)/E)≥3P, E≥F, n≤A. Its 2/3 cluster scalar intervals become feasible eventually by the source's balanced-degree arithmetic. No positive-f hidden reserve.
- f<0: AOP-2-HalfDensity-NegativeF-WeightedTripleRawTwoPole-RobustLowMomentRank-Candidate.md (13,846 B, separately independent PASS PARTIAL only), supplemented by AOP-2-HalfDensity-NegativeF-AllBoundedOffsets-ActualLiteralStrata-JointFullRank-Nge3-Candidate.md (15,997 B, independent PASS full rank all s=−f>0). The latter genuinely completes high literal rows on the actual low+moment kernel for all signs of d0, including bounded Δ; no leftover invisible variables. It consumes n≥3,ρ>2, fixed s>0. No need separate s≤g omission gates in this case.

## 3. Complete bounded f cases for n=2

A≥5 at min a≥7, and ρ>2 in fact gives A≥6.
- f>0: AOP-2-HalfDensity-N2-AllPositiveBoundedF-TwoExpandingPoles-HermiteActualPseudoSpare-Candidate.md (17,112 B, independently PASS archived0514/0515). Actual linear N fitting both pole values, expanding Hermite pseudo-spare with exact final projection.
- f=0: same accepted f0 source as §2, valid n=2,A≥6,ρ>2.
- f=−s, 1≤s<g: put g'=g−s,D_h=ceil(hg'/E). If D_h≥9 use actual physical triple module AOP-2-HalfDensity-NegativeF-SharedTripleShortBlocks-HeterogeneousReserve-OnePole-Candidate.md and full n2 cluster-local addendum AOP-2-HalfDensity-NegativeF-ClusterLocalMonomialRoots-FullN2Scope-Addendum.md (accepted 0484/0488/0489 provenance). If D_h≤8, eventually g'≤4 because h/E→ρ>2; even g'=4 gives product eventually >8, so in fact ≤3 for arbitrarily large widths, but ≤4 suffices. Then g'≤n(A−n−1) since n=2,A≥6 ⇒≥6. The accepted AOP-2-HalfDensity-NegativeF-SmallReserve-DonorSpecificLowHoles-TwoScale-Candidate.md applies in this regime. Exact t≥3P, E≥F, D_h≥1 eventually.
- s=g: AOP-2-HalfDensity-NegativeF-AllReserveConsumed-Sg-Boundary-Addendum.md (accepted all reserve consumed boundary) gives w=E, z_A=h, t=z−h≥3P, genuine one-pole+degree-one spare.
- s>g: write v=s−g>0. Exact d0 E=h(F−v)+Δ.
  * d0>0, v≥F or 0<v<F and Δ≥d0(v+1): accepted physical two-band internal bad literal proof AOP-2-HalfDensity-NegativeF-InternalBadLiteral-SharedBottom-WeightedPrefixCapture-Candidate.md together with AOP-2-HalfDensity-NegativeF-InternalBadLiteral-TwoBandCycle-AllPerDonorCapacity-Candidate.md; root immutable 0503 75c66124f2c38198ecb13d7e071887b8f9e5ea04 verified20/20. All actual one/two-band capacity.
  * d0>0, 0<v<F and Δ<d0(v+1): AOP-2-HalfDensity-N2-BothNegative-TinyRoom-OnePole-InternalDualSource-Strata-FullRank-Candidate.md (17,892 B; root independent PASS 0537 fb606911c085368242fc9757f66ae888173888af). Exact internal/free triple literal rank fills the tiny room.
  * d0=0: true floor implies v≥F. If v=F, Δ=0, inherited exact PAPER ceiling at the PERFECT rank supplies independence; if v>F, root explicitly confirms true floor PASS in 0537 fb606911… via same internal-only incidence (the separately named candidate AOP-2-HalfDensity-N2-ZeroOtherOffset-OnePole-InternalLiteral-ExactAddendum.md describes this arithmetic, but independent archive acceptance claimed only as root-confirmed 0537 scope). No unverified duplicate addendum needed.
  * d0<0: AOP-2-HalfDensity-N2-OppositeNegative-WeightedHermiteExpandingTwoPole-FullRank-Candidate.md (19,385 B, root independent PASS). v>F and Δ strictly positive-linear proved exactly, genuine two-pole expanding linear N and actual visible literal ordinary domains; the discarded bounded invisible input columns are paid by Δ, no dropped output rows.
Thus no uncovered fixed f,d0 case at n2,ρ>2.

## 4. Complete bounded f cases for n=1

P=A−1=a−2, g=P, F=2P. In sorted variables E_old=a c−r, d_old=E_old−c=(a−1)c−r, f_old=E_old−(c+P). Exact 2d_old=c−f. For this half limit E_old/c→3/2, so f_old≥2, c≥24a, strict balanced eventually. The independently accepted charged high floor gate 2d_old≤c+a−4 is EXACTLY f≥4−a=−(P−2). Use prior AOP-Arbitrary-MinAxis-Signed-Charged-High-Floor-b24a-20261230.md independent immutable checkpoint0111 5b7d4f44528a1845f2f890ccc618dc26e6851b21, audit AOP-Arbitrary-MinAxis-ChargedHigh-Independent-Audit-20261230.md blob818d98366da16dfacf3ee819144a5d12a2df2770. This covers all f≥0 as well as s≤P−2. No n1 degree-one spare or n2 interpolation imported.
- s=P−1=g−1: AOP-2-HalfDensity-N1-SMinusOne-DisjointOmissionDualRows-ActualTiedLiteral-Candidate.md (10,518 B, root independent PASS). Common GL of actual disjoint omission dual rows, true tied N constant and literal row-full; d0>0 follows signed count v=−1<F.
- s≥P=g,d0≥0: AOP-2-HalfDensity-N1-NegativeAtLeastG-DirectMomentElimination-LiteralLineStrata-Candidate.md (13,005 B, independent PASS). One-pole exact degree-zero N elimination, actual nonzero transverse literal lines and uniform high scalar rank strata.
- s≥P,d0<0: AOP-2-HalfDensity-N1-OppositeNegative-SelectedLabelDominance-ArrowCycleActualRank.md (19,917 B, root independent main audit PASS after exact readback). Genuine degree-zero N two-pole tied arrow groups and actual jointly generic selected label/pole arrays, cyclic extra moment Vandermonde and rational separation of actual literal from moment span. Exact Δ= z(v−F)−(h−z)(w+F)>0 grows linearly. No hidden degree-one interpolation. This completes the formerly uncovered opposite orientation branch.
Thus all signed bounded f,d0 pairs at n1 as stated.

## 5. Moving half offsets and exact residual distinction

For fixed a and half limit ratio R>2, prior dispatcher AOP-ThreeFactor-Min7To160-FiniteDispatch-Thresholds-And-RemainingAffineOffsets-20261230.md §§5,8–9 gives absolute positive-f gates (for either correctly oriented positive half chart), including A2,n≥5 grouped literal/linked raw f≥3g, general n,A≥3 or n2,A≥4 f≥ceil(3g/(A−2)), and n1 charged f≥4−a. Its exact finite arithmetic gates must still be checked at concrete finite widths; these sources apply eventually on half-approaching sequences under their exact assumptions. In particular if f is unbounded and no positive threshold applies, then after suitable subsequence f→−∞, d0=(h(F+g+f)+Δ)/E→−∞, hence opposite orientation f'=−d0→+∞, with n'=A−1,A'=n+1. This is in the prior absolute positive-f regime (A'≥2, either A2 or general n',A'≥3). Conversely f→+∞ itself meets the smaller orientation positive threshold (or n1 charged). If neither positive threshold fires, both offsets are bounded by identity, hence finite pairs and §§2–4 apply. Therefore for EVERY sequence tending to a fixed half limit R>2, the lower critical rank is correct eventually, subject to the exact already accepted dispatcher hypotheses. No unclassified infinite affine half-offset strip remains in this separated-ratio scope. This is a sequential eventual result, not an explicit optimized common finite threshold.

## 6. Upper dependency and remaining shape regimes

For strict sorted balanced nonperfect case, all ranks follow from this true floor and pinned prior PAPER true ceiling at immutable bc1d81d8fc7d682cf829aa767a37f898dbeffad2, Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/PROOF.md, blob c417bef05942554261e183926dcbf85f7bf0e59d. It is not a fresh complete independent Lean or paper audit; perfect floor in §3 is consumed from same dependency. Balanced endpoint and unbalanced exact law are prior separate theorems. No upper from lower alone.

For ratio limit 1<R<2 prior wide c<2b, b≥400a,t_old≥26 holds eventually, so old wide strict mathematical lower gate separately covers those fixed half limits. R=2 cannot be a half slope (odd integer denominator/numerator parity). R=1 is the near-square half (a odd) and needs its own bounded-gap and earlier short/square/graph/absolute-positive dispatcher; this note does NOT claim closure of every such fixed offset without source-by-source audit. Integer density limits, min3, finite shapes and all higher products are separate obligations. No arbitrary statement of full AOP or complete H3 Lean.
