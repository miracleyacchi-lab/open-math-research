# G60 — nonintegral first-layer ratios when the actual lane counts fit

## Theorem
Let a≥20, b≥a in the strict H3 format. Put L=a+b−2, r=ceil(abc/(L+c)), E=ab−r=L+d with 0<d<L.
Write k=floor(L/d)−1 and D=L−(k+1)d. Suppose
  1≤k≤a−2,   2c−r≤k(r−c).
Then the genuine critical tangent map has full rank abc. This covers nonintegral L/d and nonzero ceiling slack; in particular it is not a reduced-numerator statement. The exact count condition is equivalently (k+1)σ≥cD, where σ=rL−cE. The perfect case with D>0 does not satisfy this count, so it is not claimed to be included.

The proof reuses the actual matched-inactive-derivative construction of RECIPROCAL_LANES.md. We record all differences when D need not vanish. The smaller-axis reciprocal theorem in that note remains separately valid; no b≥2a restriction is added to it.

## Scheduling and receiver capacities
There are h=r−c positive high lanes and ℓ=2c−r low lanes; ℓ≥0 since Q=1+d/L≤3/2 and σ<L+c. Partition ℓ among h with at most k lows each, and assign blocks cyclically distinct first axes as before (k+2≤a). Set M_h=balanced counts, K_h=b−M_h, Kmax=ceil(E/a). Always K_h≥2 and M_h≥Kmax+1: E≥L≥3a−2, E≤1.5L, so Kmax≤1.5b/a+2.5 and b≥20. Also d> L/(k+2)≥(3a−2)/a>2. Since E=(k+2)d+D and k+2≤a, we have E≤a(d+D), hence Kmax≤d+D. Complete each reduced block to k *virtual slot labels* for the integer plan, never introducing virtual factors or rows.

When k≥2 prescribe r_g=K_g at the two high active axes. Start with full quotas also on inactive axes and spend exactly S_E=E−kd=2d+D unused units on inactive axes: first spend one on min(S_E,a−2) axes (prioritize both low-source axes if k=2), then reduce to one, then to zero. This works because kd>L/2>2Kmax≥K_{h1}+K_{h2}: the first bound uses L≥2a−2 and Kmax≤(4/3)L/a+1. Thus the number z0 of zero-quota inactive axes is max(0,a−2+K_{h1}+K_{h2}−kd), which is at most d+D, using K_{h1}+K_{h2}≤b. There are at most max(a−S_E,2) full axes. The exact integrality cuts of RECIPROCAL_LANES §2 therefore apply. A singleton loss needs (k−1)d≥Kmax+max(a−S_E,2). When S_E≤a−2, add S_E to the left to get L, and use b−2≥Kmax. Otherwise use (k−1)d>L/4≥Kmax+2 (L≥38,Kmax≤L/15+1). A pair loses at most two slots, covered by (k−2)d≥2 if k≥3 and the nonfull-low-owner condition if k=2. Three or more never lose capacity. Here d>L/(k+2)≥L/a>1, so d≥2.

For k=1 prescribe high active counts K_h−1; their sum is at most 3L/a<d. Put zero on the low owner's axis and fill eligible inactive quotas as in the pinned proof.

Retain the ordinary low vector and exactly K_g−1−ρ_{g,l} low derivatives in each inactive axis after assigning the holes. This is exactly M_owner−1 low derivative labels per actual singleton. Delete the virtual slots and only their quotas, before choosing any true factor.

## Matching actual derivative labels and raw lifts
For the high full plan with k≥2, the number of matched inactive derivative pairs is
  P=kd−K_{h1}−K_{h2}−(a−2)+z0.
At a source h the total specified cost including active export is
  P+K_other−1=M_h−d−D−1+z0≤M_h−1.
After removing slots, that cost can only drop. At k=1 the identical previous count d−K_h−s_+ applies and is ≤M_h−1 because d≤b−1. Node fill uses the same literal normalized tangent and difference rows, with common high third export line w. The aggregate derivative surplus at a reduced block with l actual lows is now
  (k−l)d+D−2+h_act
where h_act is the number of high active axes with positive actual export. It is nonnegative for l<k because d≥2, and for l=k since h_act=2 and D≥0. Thus no underfill is hidden by the virtual planning step.

The irreducible raw lifting construction of RECIPROCAL_LANES §4 applies unchanged. The only dimensional test sensitive to D is the availability of lifts at an inactive g when the prior matched and centre projections already span V_g. For k≥2 one has, in the full plan,
  b−P−2=d+D+K_{h1}+K_{h2}−2−z0 ≥ 2Kmin−2.
This pays K_g−r_g at a positive quota and K_g−2 at a zero quota (both ≤Kmax−1≤2Kmin−2). Quota deletion only increases b−P−2. When k=1 the previous lift estimate uses just d≤b−1, Kmin≥2 and Kmax−Kmin≤1, unchanged. All second factors entering the per-block chart are actual raw labels, and the finite-ε block nonzero conditions again intersect on the common unrestricted parameter space before the final λ lift. The original integer-grid conclusion follows.

## Exact nonreciprocal infinite family
For every integer d≥20 set a=20, b=3d−17, c=42d−256, L=3d+1, r=56d−341. These dimensions satisfy the strict range and b≥2a. One has E=4d+1 and σ=15d−85 strictly between zero and L+c=45d−255, so r is the exact critical rank. Here k=2, D=1, h=14d−85 and ℓ=2h−1. Thus every such format is proved. Its reduced numerator r/gcd(r,c)=r tends to infinity since 3r−4c=1. It is outside the G59-R bounded-numerator condition; we do not claim it is outside every other archive construction.

## Remaining obstacle
Count-deficient nonreciprocal formats with (k+1)σ<cD require coordinating several high lanes of different directions, not just reassigning the same holes. This proof does not handle them, arbitrary first-layer H3, or general noncontained Gale. No Lean proof or official acceptance is asserted.
