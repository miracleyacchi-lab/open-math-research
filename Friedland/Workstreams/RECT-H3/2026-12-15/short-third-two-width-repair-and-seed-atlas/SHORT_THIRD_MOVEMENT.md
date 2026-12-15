# Direct short-third contact exclusions

Let c<L, let δ=L−c>0, and keep the exact generic conormal and contact notation of the shared workstream:
N=ab, r=ceil(Nc/(L+c)), E=N−r, h=r−c, σ=rL−cE; p=dim P, s=dim(P∩K_i), w=p−s, m=dim J_i, j=rank of the restricted pair Hessian, H=dim Σ J_i, ν>0 the annihilator dimension, and Δ=(a−1−k)(b−1−k). For generic p<c, H=E−p and s≥1. In particular c−w=c−p+s≥2. No assumption of independently general contact subspaces enters the following calculation.

Use the pinned exact movement inequality
  (c−w)(H−m)+ν+σ+wΔ≤h m
from CONTACT_PLANES and the underlying genuine contact lift (the movement inequality itself holds also at c<L even though the subsequent divided bound H≤rm/(c−L) does not). Since c−w=m+j−δ, this is equivalent to
  (H−h−m)m + (j−δ)(H−m) + ν+σ+wΔ ≤ 0.             (1)

If m≤H−h, then j≤δ−1: otherwise the first two terms in (1) are nonnegative and ν>0. It follows **exactly** that
  m ≥ c−p+s+1 ≥3.                                  (2)
For a≥7,b≥a; or a=6,b≥7; or a=5,b≥10, one has ab≥4L−2. Since δ≥1, Nδ/(2L−δ)≥N/(2L−1)≥2. Using E=floor(NL/(2L−δ)) gives 2E−N≥1 even after rounding. Hence H−h=2E−N+c−p≥2. In all these ranges, every p<c candidate with m≤2 is excluded for **every** c<L. (If the proportional bound fails, (1)–(2) still apply whenever the actual H−h≥m.) This is independent of the geometric width lift and does not require its certified bases.

An additional actual mixed-Hessian restriction, independent of any auxiliary submersion: Let A=a−1, B=b−1 be the own-pair quotient sizes and R=r−1 the number of projected old radials. For any equivariant U of dimension u in the first quotient with u<A and
  (A−u)(B−u)>R−1,
the span of the old products intersects U⊗C^B trivially. To see uniformity over arbitrary U, take a supported combination of n products. If n≤B, their second factors are independent, so all first factors with nonzero coefficient belong to U. Otherwise n>B≥A; for fixed generic first factors and any U, their quotient matrix has rank A−u; every full-support coefficient vector preserves this rank. Requiring the product-linear combination to vanish modulo U imposes B(A−u) independent linear equations on the second factors, versus at most (n−1)+u(A−u) parameters for the coefficient vector and U. The strict displayed gate excludes this incidence even after union over the supports. Finally an equivariant proper U cannot contain any old first label generically, as it would then contain every one and they span the first quotient (if R≥A, as in strict H3). This proves the assertion.

Take U to be the first projection of the chosen symmetric contact plane of G56 (or of its pure-first strip) whenever the displayed gate holds. Its mixed-product space M is inside U⊗C^B; thus the old radial intersection with that product space has dimension zero, and the standard common-Hessian annihilator count gives μ≤d−s=H−m−j. This needs no auxiliary submersion or independent choice of U. These direct inequalities constrain actual noncontained candidates but do not alone establish full short-third H3.
