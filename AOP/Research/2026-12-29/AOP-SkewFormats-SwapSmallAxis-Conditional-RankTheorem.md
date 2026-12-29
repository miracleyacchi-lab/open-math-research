# Skew formats: choose a small genuine last factor instead of the largest

30 December 2026 JST. Mathematical sufficient criterion, conditional only on an explicit actual lower-rank base independence input. Uses audited no-width double-occupancy and partition irreducibility sources. It gives an alternative region in moderately highly skew formats, potentially useful with the existing 3-factor rank results.

Consider a genuine format (c,a_2,…,a_m,D), m≥3, where c≥4 is a minimum vector dimension and D≥max(c,a_2,…,a_m) is the largest actual axis. Set
  M=product_{i=2}^m a_i, s=sum_{i=2}^m(a_i−1), 
  D≥3(s+c−1), N'=MD, S'=D+s−1, 
  X'=MD/(D+s+c−1).
Assume X'≥2S'. For each of the two actual adjacent critical ordinary ranks p of the original format, let k'=floor(p/c). Require that k'+2 genuine ordinary affine tangent spaces in the new base (a_2,…,a_m,D) be independent. This last premise follows, e.g., if that genuine base is already known to have every subcritical secant independent: 
  N'/(S'+1)−(k'+2)≥X'(c−1)/(S'+1)−2−1/c>0
since X'≥2S', c≥4, S' large in the given gates. No assumption that AOP is generally true is allowed; use an actual certified result for the base or direct evidence of this rank.

Then every secant of the original format has expected dimension.

## Proof
Choose the c axis as actual last, with other factors the indicated base. Write θ=D/(D+s+c−1)≥3/4. The ordinary critical real rank is c X'=c M θ. For either adjacent floor/ceil p, k'≥2S' because X'≥2S'; also k'≤X'+1/c, k'≥3M/4−1−1/c, p≥3M−1 since c≥4. All base independence provided by the explicit premise. Exact penultimate room of double occupancy:
  N'−(k'+2)S'−(2k'+2)
  ≥X'(c−2)−(S'+2)/c−2S'−2 
  ≥2S'(c−3)−(S'+2)/c−2>0,
using c≥4 and S'≥3. p<N' since N'−cX'=S'X' large. Thus the true high-pair occupancy and room gates hold for either critical; if q outside k'S'..(k'+1)S' use sign-compatible pure slice grouping.

We check the genuine partition irreducibility criterion (P) of AOP-Unequal-DoubleOccupancy-PartitionIrreducibility-MixedScale-AllRanks.md, so no p>B requirement when last is small. First X'≤M and X'≥2S' imply 2D≤M since S'=D+s−1 with s≥1. Moreover D≥3(s+c−1), middle dimensions≥c≥4 and m−1≥2 give
  M≥2D≥6(s+c−1)≥54.

For any nontrivial partition I|J of the new base, take α=N_I≤β=N_J. If the side I contains the largest D, then β is a product of a subset of middle dimensions and β≤M, α≤β≤M. The z=max(0,p−α+1) simple-point budget is ≥3M−α≥β. Thus the partition is harmless by pure coverage.

Otherwise J contains D. Then α is a product of middle dimensions, α≥2, α≤sqrt(MD)≤M/sqrt(2)<5M/7. Set t=max(0,k'−α+1). We show t≥β/D=M/α using convexity of x+M/x on [2,5M/7]. Its maximum there is max(M/2+2,5M/7+7/5), both strictly below 3M/4−1/c for M≥54 and c≥4. (First difference M/4−2−1/c>0; second M/28−7/5−1/c>0 as 54/28>1.65.) Hence
  k'−α+1≥3M/4−1/c−α≥M/α.
The actual largest-axis tangent coordinate-ruling lower bound in sub-Segre J is τ_J(t)≥min(β,tD)=β. The partition premise (P) holds, regardless z−t≥0. Every partition has now been verified by actual pure/tangent geometry, so the generic low-cokernel forms are irreducible.

Apply the audited no-width double-occupancy theorem with partition irreducibility replacement, as all pair and room gates hold. Both critical ranks exact, all ranks by subsets/span extension.

## Simpler sufficient range and limitations
The inequality X'≥2S' follows already from D+s−1≤3M/8 and D≥3(s+c−1), since θ≥3/4. Thus in this skew regime the original largest axis may be as large as order M≈N_original/c, rather than order N_original/(sum base dims times factor count). This is meaningful with the true rank premise for the smaller-factor-count base. It is especially useful when that smaller base has independently established all-rank or sufficiently far-rank results for its dimensions. The theorem is conditional on that base rank premise; no deduction of global AOP by circular induction is made, and no claim that every highly skew format satisfies these inequalities. Binary last c=2 is not covered (initial pair room can fail); c=3 can be treated under a stronger room gate but is not asserted here.