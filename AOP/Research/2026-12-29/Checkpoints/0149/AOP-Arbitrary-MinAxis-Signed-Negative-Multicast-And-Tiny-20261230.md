# True floor in the negative multicast and all small-Y regimes

30 December 2026 JST. Paper mathematics; independent audit requested. In 4≤a≤b<c<(a−1)(b−1) put L=a+b−2, r=floor(abc/(L+c)), E=ab−r, Δ=abc−r(L+c), f(j)=j(L−j+1). Assume c>L, s≥60, sL<E<f(s+1). Set W=s(s−1), Y=E−sL>0, κ=W+Y<L. The actual r-point tangent rank is r(L+c), provided either
  (A) Y<W; or
  (B) Y≥W and Y²+2WY≤(s−21)LW.
In particular these cover the whole negative interval when L≤(s−23)W. This uses the exact G≤(q+1)W fallback from the separate signed NEGATIVE_BEYOND note only when L≤2κ in case (A); outside that fallback the present proofs do not depend on the signed peeling argument.

Immutable source references, each fetched at e4a9da0519249347ba7059daf27d2121e06b2634 under Friedland/Workstreams/RECT-H3/2026-12-15:
  • bounded-gale-closure-and-extended-negative-routing/MULTICAST.md, blob bf2da4880f9f885e6b07949bfe161abe47b57f91;
  • same folder SMALL_Y.md, blob 3738a0d55f5e5216b4fe4fe3febf02b3800562be;
  • all-c-coverage-and-mixed-hessian/FREE_M.md, blob d53341178be1d66163cc57dc5923530c1882d6a3;
  • linear-50-and-global-negative-packets/WIDE_FREE.md, blob dd0a34f02b1d865acec5f3ca20fd40bc4de144fe;
  • contact-planes-and-global-negative-peeling/NEGATIVE_BEYOND.md, blob 16109b86bb5c14508f4590471d35f9013210754a.
Consume the stated original physical owner/exterior and shared-unit geometry with the new signed counts below; do not invoke an original ceiling conclusion at the floor.

## 1. Exact full owner and exception counts

Take c owner groups of s marks and v=r−sc actual exception labels. Since v=(cY−Δ)/L>(c(Y−1)/L)−1≥−1, v≥0; also v<c as Y<L. Their physical total is exactly r. If c>L, then r>ab/3 and a≥2s+1: the latter follows from sL<E<ab/2+1 and a≤2s implying ab≤2sb while 2sL−2sb=2s(a−2)>1. Put δ=f(s+1)−E≥1. All actual radials, including those for every exception, are used in the quotient. There are no extra exception labels when rounding changes sign.

All ordinary demands P_i below are chosen so that the true residuals d_i=κ−P_i sum to cY. Thus total ordinary demand is exactly cW, the real supply from all c owner stars. Each active cluster's residual total is exactly mL, where m is its actual number of exception labels. All other d_i sum to precisely Δ=cY−vL and will be kept as intended conormal, not forced zero. A normalized shared unit may pair any two clusters; after the same leaf specialization the equations separate as in MULTICAST §§2–3.

## 2. Medium Y and large Y: rotate only enough real hosts

Use this section for 20≤Y<W with L>2κ, or for (B). Define
  B0=ceil(Δ/Y),   c'=c−B0=floor(vL/Y).
The c' hosts carry all active clusters, and the B0 other groups are inactive **singletons** with no exception. Assign d_i in [0,Y] over these singletons summing to Δ, for instance Y on the first B0−1 and the remaining positive amount on the last; when Δ=0 there are none. Hence their P_i belong to [W,κ].

For 20≤Y<W split the v active exceptions one per cluster. Since v>(c/L)(Y−1)−1>Y−2, the number of active clusters is at least 19. For (B) put M=s−20 and split v into m=M−1 or M exceptions per cluster. This is possible because v>Y−2≥W−2≥M(M−1): with k=ceil(v/M), the deficit kM−v≤M−1≤k can be spread one per cluster. In particular the cluster count exceeds ten. For each cluster put h=floor(mL/Y) and A=mL−hY. The sum of the h is at most c' and the sum of the ceilings of mL/Y is at least c'. Assign h or h+1 hosts with that total (only use the upper size when A>0, though the formulas also allow A=0). Thus every active cluster gets genuine owners, and no shortage is supplied by an extra ghost exception.

At size h+1 the cluster demand is (h+1)W+Y−A. Give W to all hosts except one of demand W+Y−A≤κ. At size h the demand is hW−A. In case (B) the displayed inequality gives (M−1)L/Y≥Y/W+2, hence every lower cluster has (h−1)W≥Y>A and positive demand ≥W. Allocate demands zero or W, with at most one W increased by the small remainder <W; this stays ≤κ since Y≥W. In the medium case m=1 and Y<W, give zero to one owner and W to the others plus increments of total W−A, at most Y each, at most one odd. Indeed (h−1)(Y−1)>W follows from L>2W+2Y; the even room is at least (h−1)(Y−1), so fill even increments and at most one final unit. Thus every cluster has at most one odd positive list; all nonzero original lists are ≥W, and its total is ≤kW+Y when its host count is k. All inactive singleton counts satisfy the same properties.

Now apply exact MULTICAST §2 template and source matching: odd endpoints number 2B, subtract one from each, place W−2 templates with one genuine shared unit and the ordinary W templates. No unmatched rounding or excess template is needed because total demand is exactly cW and W is even. Positive adjusted lengths remain ≥W; each cluster meets at most two short templates and its packed list demand is ≤kW+Y. Inactive singletons are ordinary only and fit the same assignment and forbidden degrees. In the medium case use K=L/20+1, and in (B) K=ML/Y+1. The bounds, including at least nine clusters for the B=1 or2 choice and the joint constraint that no ordinary source serves three owners, are therefore those of the source literally.

For active cluster geometry use MULTICAST §§3–5 at m=1 and WIDE_FREE rank/exterior estimates for m=M−1,M. The sizes, individual counts s(4+Y/W), c/2 Hall bound, fixed equations and source dimensions are unchanged, since r>ab/3 and a≥2s+1 were established above. In particular for (B) use the genuine image (2), joint support case split, and N>mL+2aK+b, N≥4a−6, f(2s)−E>mL+K+2 with exact same constants. Active residuals total mL so the unchanged joint argument kills every active conormal. On an inactive cluster there are no exception arms, and the fixed system has N+d_i dimensions before the exterior generic pure tests. These N further scalar tests have full rank N, because decomposable evaluations span the dual of the fixed matrix space; this includes the fixed normalized system when the inactive singleton is a shared endpoint. Its nullity is at most d_i. No synthetic columns have been used.

## 3. Tiny Y, including v=0

For 1≤Y<20 with L>2κ use original SMALL_Y chains on a new signed allocation. Give each of the v active one-exception clusters residual L, by floor(L/κ) owners with residual κ and at most one partial owner of residual ℓ=L mod κ. Make floor(Δ/κ) inactive singleton owners of residual κ and, when Δ mod κ>0, one more inactive singleton of residual d=Δ mod κ. All other owners are normal inactive singletons with residual zero. Total marked residual is vL+Δ=cY; hence genuine ordinary demands total cW. There are at most v+1 partial positive-demand non-normal clusters. The number of non-normal hosts is bounded by
  cY/κ+v+1 < .009 c,
and v+1<.003c, using κ≥3541, c>L>2κ, Y≤19 and v≤cY/L. Thus normal inactive singleton hosts comprise >.991c. There are enough actual hosts and the active cluster size is bounded by K=L/W+1. If v=0, then Δ=cY, and there is no active cluster to certify; the same inactive scheme is literal.

The sum of partial residuals is at most cY/2. If v≥1 note L−2ℓ≥κ+1 because floor(L/κ)≥2, whereas 2d−Δ≤κ−1. Hence vℓ+d≤(vL+Δ)/2. If v=0, use Δ=cY>L>2κ, which gives d<κ<Δ/2. The exact parity and chain proof from SMALL_Y now applies with at most v+1 seeds in place of v. Briefly, after reserving a unit on each pair of odd demands, normal inactive adjusted lists have length T+ρ, with T=W,ρ=Y for even Y, and T=W−2,ρ=Y+1 for odd Y. Each positive partial list below T starts a chain at shortage ≤its partial residual. A real template of size T completes the current list and sends the complement to a fresh normal inactive singleton; new shortage drops by ρ until at least T remains. Thus at most cY/(2ρ)+v+1 templates and fresh owners are consumed. This is <.503c for even Y and <.478c for odd Y. In the even case B≤(v+1)/2<.0015c; enough full templates and untouched normal singletons remain, including the short-template avoidance prefix. In the odd case B>.991c/2, enough short templates. After chains every residual is at least W−2 and each remaining template visits at most two lists. Each cluster meets at most four ordinary templates. For the even short-prefix assertion explicitly, untouched normal singletons number >.991c−.503c=.488c, far more than B+1; place their full lists first, and the B short tiles cannot reach an endpoint (each normal list length ≥W−2). Odd shared endpoint Hall is as in SMALL_Y, since B>4. The original clean-source assignment with K=L/W+1 and 6K+9<c applies.

The m=1 active geometry uses exactly its source fixed-label and exterior estimates with K≤L/20+1 and at most four ordinary sources per cluster. Each active cluster's total residual is L, as required. Each inactive singleton, at any d_i∈[0,κ], has actual conormal dimension at most d_i by the same independent exterior scalar evaluations just explained; therefore their entire contribution is ≤Δ. Sharing a normalized unit with an active cluster changes only the explicitly kept special cells of that source geometry.

## 4. Fallback and rank conclusion

In (A), if L≤2κ, then Y<W<J, q=floor(L/J)=1 and G=L−2Y≤2W; invoke the signed negative-peeling theorem with that exact gate. Otherwise §§2–3 exhaust (A). For (B) the displayed cubic consequence follows from Y<L and L≤(s−23)W, giving Y²+2WY<L²+2LW≤(s−21)LW.

Use nonempty common opens, persistence of the source regularized divided genuine tangent columns, and actual radial quotient lift exactly as in the original manuscripts. In each regime the true total conormal is at most ∑inactive d_i=Δ, so the actual affine tangent rank equals abc−Δ=r(L+c). These are subabundant proofs; the old spectra and ceiling exception rounding are not adopted.
