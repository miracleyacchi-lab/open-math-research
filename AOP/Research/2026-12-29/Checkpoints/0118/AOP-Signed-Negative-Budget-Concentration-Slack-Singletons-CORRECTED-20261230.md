# Signed negative-budget concentration with deliberate singleton corank

30 December 2026 JST. Paper-level transfer of the actual negative-budget model; secondary audit requested. No Lean, no claim that the gate holds throughout the central range. The source is [CONCENTRATION](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/CONCENTRATION.md), blob ebe29fcbf500fe4803bd5ee02591536abdfe5956. Its independent geometric inputs (actual packets, bridge normalization, rectangle tests and exterior incidences) are consumed as referenced in its §§2–4. The paper's critical ceiling exception count is not reused.

Let a≤b<c be strict balanced, L=a+b−2, c>L, r=floor(abc/(L+c)), E=ab−r, and choose integer s≥4 in the true negative layer
  sL<E<f(s+1),  f(z)=z(L−z+1).
Put W=s(s−1), Y=E−sL and κ=W+Y. Define the **actual** exception count v=r−sc and the residual δ=cY−v L=abc−r(L+c)∈[0,L+c). Here v≥0 since vL=cY−δ>−L. Assume v≥1 for the following gate. It need not equal floor(cY/L): the true floor slack can be as large as L+c−1. Choose m≥1 and use
  h=ceil(v/m), m'=v−(h−1)m, K=ceil(mL/κ), K'=ceil(m'L/κ),
  u=floor(κ/2), N_0=r−Ks−m−κ−3, B_δ=ceil(δ/κ).
Require all the following exact inequalities:
  (h−1)K+K'+B_δ≤c, 2κ<c, 6K+2u+1<c,
  a≥3s+m, sκ+9≤(a−s−m)(b−s−m),
  N_0≥4a−6, N_0>mL+2aK+b,
  f(2s)−E>(K−2)κ+K.                                                 (F)
Then the genuine r-point affine tangent rank is r(L+c); no padding assumptions on r are used.

## Exact exception, ordinary and residual budget

Use s owner labels in every one of c third slices. The v remaining actual labels are exceptions, assigned to h clusters: the first h−1 each occupy K owners and host m exceptions; the last occupies K' owners and hosts m'. Allocate their residual budgets d_i to sum to m_0 L in each cluster of m_0 exceptions, saturating the first owners to κ and leaving the final remainder in [1,κ], as in the source. Reserve B_δ additional singleton owners with no exceptions and residual budgets in [1,κ] summing to δ (if δ=0 there are none). All remaining singleton owners have zero residual budget. This accounts for exactly r=sc+v actual labels and c owners. The first inequality of (F) is the added headroom required for these extra slack singletons; suppressing it would be an incorrect floor transfer.

Set the ordinary demands P_i=κ−d_i. Their total is exactly
  ΣP_i=cκ−(v L+δ)=cW.
There is at most one positive list in each cluster, including the slack singletons. Hence every tiling and **real** packet step in CONCENTRATION §2 applies: pair odd lists, mark one normalized undirected bridge per pair, distribute the remaining units, pack two even pieces per template, and match templates bijectively to the c actual owner groups. Its forbiddance bounds 6K and 2u+1 are unchanged, since every active cluster has at most K owners and slack clusters have one owner. No extra hypothetical exceptions or copies of missing ordinary tests enter this layout.

## Exact rank after the normalized split

The source's per-cluster tests of §3 apply with the same fixed marks and rectangle counts at the current r. They give spaces before the N generic exterior scalar radial tests of dimension N+d_i, and exact compatible exception output for each active cluster. Its §4 exterior incidence proves zero kernel in every active cluster: its hypotheses use the identity Σd_i=m_0 L in that cluster (so the required inequality still holds), the one-support threshold E<f(s+1), the two exact lower bounds on N_0, and the f(2s) inequality. The same source argument kills the zero-budget inactive singletons.

For a slack singleton there are no exceptional outputs, and its N+d_i-dimensional space of genuine bilinear forms is subjected to the N independent actual exterior radial evaluations. A generic pure pair is outside the vanishing set of any given nonzero remaining bilinear form (the pure pairs span); choose one at a time until every one of these N constraints has been imposed independently. Thus the remaining kernel has dimension d_i, exactly the allowed deliberate slack. This holds also for a normalized bridge pairing the singleton with another cluster: the source's two directed normalized tests and endpoint radial tests are separated among matrices, the preserved exterior labels are free, and the extra partner anchor is already among the at most three fixed additional labels allowed by N_0. The generic rank claims at the distinct clusters are nonempty opens in one actual parameter family; take the same finite intersection as in the source. The total residual conormal in that normalized limit has dimension Σ_slack d_i=δ. Reversing the actual normalized limits and adding separated radial arms therefore gives generic rank at least abc−δ=r(L+c); the literal tangent row bound makes equality.

This is a conditional signed concentration theorem, not an arithmetic proof of its conditions over every negative layer. In bounded aspect and with s≫√L, κ=W+Y and the true negative-layer hypothesis can fail before testing (F), since s² already exceeds L; the canonical positive-budget regime needs another argument. The proof addresses the rounding sign issue in the negative-layer geometry without pretending that the ceiling exception budget ceil(cY/L) is available.
