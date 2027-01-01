# Effective finite envelope for all near-balanced intermediate three-factor formats

2027-01-01 JST. This is a mathematical threshold synthesis of the already independently accepted CP0586 near-square/short/wide results, with an explicit check of all arithmetic and finite scheduling hypotheses. It is not a tangent-rank scan, nor closure of the finite remainder, nor a new independently checked Lean version of the inherited ceilings.

## 1. Statement and scope

Sort vector dimensions a≤b≤c, with 7≤a≤160 and b≤c<2b. Put P=a−2, L=b+P, D=L+c, R*=abc/D, r=floor R*, R=ceil R*. Since a≥7,b≥a, these formats are strictly balanced (c<(a−1)(b−1)). We give an explicit integer B_near(a) such that for every b≥B_near(a) in THIS wedge c<2b, both critical ranks and hence all positive secant ranks have their expected affine tangent ranks, relative to the inherited separate PAPER ceilings wherever consumed.

The intermediate leftover in this wedge is now confined to the finite arithmetic envelope
    7≤a≤160, a≤b<B_near(a), b≤c<2b.
This is a containing box, not the true list of unresolved cases within it: all earlier exact signed gates, perfect points and other accepted constructions can further remove formats. Its size is not a residual count or completion percentage. It is not proposed to exhaustively scan the enormous conservative envelope. The rest of the comparable-aspect fixed-minimum proof CP0586 (c≥2b) remains its already established eventual conclusion, not an effective bound in this work.

The previous compactness proof CP0586 reduced the whole three-factor intermediate minimum to a finite remainder without evaluating B_a. This note makes the near-balanced wedge effective by tracing the exact small-gap integer/half-integer chart gates and supply schedules. We do not claim a new rank theorem outside the previously accepted source geometry.

## 2. Short, diagonal, wide c<2b, and the separate square upper

**Strict short:** b<c≤L, τ=L−c∈[0,P]. Prior V3 gives actual tangent independence at r0=floor(a(2b−τ)/4). Exact difference
    R*−a(2b−τ)/4 = aτ(2P−τ)/(4D)
is nonnegative and strictly <1/4 when D>aP². Since D≥2b+P, take
    B_short(a)=max(a, floor((aP²−P)/2)+1).
Then r0 is the actual floor. The diagonal τ=0 (c=L, t=c−L=0) has exact equality for every b, even before this threshold. An independent V3 rank theorem is being used, not any rank conclusion from this arithmetic alone. When b<c, the separate prior strict PAPER theorem supplies the ceiling; it is a pinned mathematical dependency at bc1d81d8fc7d682cf829aa767a37f898dbeffad2, not a new full-chain re-audit.

**Strict wide:** actual independent signed long-third proof from CP0105 gives true floor for a≥7,b≥400a, t=c−L≥26 and c<2b. Its audit explicitly has these inclusive/exclusive inequalities. Thus take B_wide=400a. We do not apply it at t≤25 or c=2b.

**Square c=b, even a=2s:** previously accepted explicit floor proof gives independence once b+s−1>s(s−1)^2, so B_sq=max(a,s(s−1)^2−(s−1)+1). The separate previous all-even square PAPER source at bc1d81d8fc7d682cf829aa767a37f898dbeffad2 (blob 5a81d4f1c6a49d73b5668778cf39a07e58fdc14a) supplies the ceiling throughout a≤b for even a≥8. Strict V24 ceiling is NOT used for square. The paper source's complete dependency chain is not newly checked here, so the all-rank conclusion using it is explicitly inherited mathematical status, not Lean.

**Square c=b, odd a=2s+1≥7:** write b=2m or 2m+1. Let
    F_b=a(a−2)b/[2(a+2b−2)]=s²−1/4−aP²/[4(2b+P)].
At b≥B_short the final subtraction is <1/4. Even width real rank am−F_b therefore has floor am−s² and ceiling am−s²+1. Odd width real rank am+s+1/2−F_b has floor am−(s²−s) and ceiling one larger. This checks both literal plateaus. In the actual paired donor lower/upper polynomial proofs, minimal receiver width b0 is s or s+1 according to a/width parity; on its parity they need at most a b0² added width-two donors for the pure-core upper and no such extra lower threshold. Thus a uniform square threshold is
    B_sq=max(B_short, (s+1)+2a(s+1)^2).
For each parity the actual width b gives exactly (b−b0)/2 donors, an integer ≥a b0². The odd-width a=7 special case has b0=3 and 63 donors (threshold129 plus dimensional plateau), also covered by this bound; no need to extrapolate the a≥9 ordinary polynomial pattern to s=3. The independent odd even-width floor and upper and odd-width/A7 polynomial proofs are separate actual rank sources. Thus no square width parity or special case is silently put under strict ceiling.

At any of these dimensions both critical ranks imply all ranks: delete marks from an actual independent floor tuple for all lower ranks, append marks to an actual full ceiling tuple for all higher ranks. Perfect ranks have equal floor/ceil (strict V24 upper then gives independence too). Exactly c=2b belongs to the other aspect region and is outside this statement.

## 3. The only remaining narrow strip of gaps: t=q=1,...,25

Now c=b+P+q where q is an integer 1…25. The exact real rank is
    R*=a b/2+a q/4−a q(2P+q)/[4(2b+2P+q)].
The first term plus aq/4 is quarter-integral. Take a common elementary plateau bound
    B_pl(a,q)=max(a,P+q+1,
                   floor((a q(2P+q)−2P−q)/2)+1).
For every b≥B_pl the positive correction is strictly <1/4, so the floor is precisely the largest integer STRICTLY below the uncorrected quarter-grid value. The additional b≥P+q+1 ensures strict c<2b. We now give explicit valid thresholds for the genuine actual small-gap floor proofs on the plateau. They are deliberately conservative and may be many orders of magnitude above the true minimal threshold.

## 4. Odd a: exact signed bounded positive f and dual-arrow group capacities

Let a=2n+1≥7, A=n+1, P=2n−1, d=n−1, g=nP, F=(n+1)P, and b have parity p0∈{0,1}. Define p4∈{1,2,3,4} as the positive quarter distance
    p4≡2a p0+a q (mod4), p4=4 for residue0.
Thus r=(2ab+aq−p4)/4 throughout this parity at b≥B_pl. Orient the physical chart with b'=c (original sorted largest) and c'=b, as in AOP-2-HalfNearSquare-PositiveBoundedF-SelectedLabelDominance-DualArrow-ActualLiteralShift. Direct substitution gives:
    h=r−n b'=(2b+a q−p4−4n(P+q))/4,
    K=A c'−r=(2b−a q+p4)/4,
    f=c'−2K=(a q−p4)/2>0,
    E=K−g, w=K+f, C=w−E=g+f, T=C+F,
    e0=(b'−h)−h=T+p4,
    Δ=abc−rD=(p4(2b+2P+q)−a q(2P+q))/4=e0 E−hT.
All variables besides h,K,E grow-parameters shown are fixed on the parity. In particular e0≥2. Use the independently accepted dual-arrow chain-pooling addendum with its exact finite conditions, not the older per-chain floor-loss bound.

Put Hmin=max(2,ceil(C/(n+1))). The following sufficient inequalities ensure the entire actual small-gap floor group:
    K≥A f+1, E≥1,
    h≥e0 Hmin,
    Δ≥e0 T.
The first two are explicit positivity/raw tall two-pole conditions. The third gives balanced target counts D_j=floor(h/e0) or ceil(h/e0) with at least2 and with D_j(n+1)≥C. Partition e0 extras into groups of size2 or3 (all e0≥2 possible). The fourth inequality gives
    D_max T≤ (h/e0+1)T≤E.
It implies D_j≤floor(E/C) and all residual chain lengths L_i−D_j≥0 for balanced C chains with sum E. The exact moment capacity is Σ_i (L_i−D_j)=E−D_j C≥D_j F. With ell_j=D_j(n+1)≥C, this means the pair-count
    Σ_i floor((L_i−D_j)/2)≥(P ell_j−C)/2≥(n−1)ell_j.
So the addendum's disjoint adjacent pair plus singleton pooling succeeds in both possible rounded D_j counts. Its actual polynomial interpolation, low packet constraints and scalar selected-label dominance are those of the independently reviewed physical dual-arrow source. In particular q_sel≤3aE/T+3n≤3E/P+3n<K=E+nP because P≥5; no prescription of unselected scalar labels is needed. Also w≥K and K>A f, the required actual raw high pair conditions. These are exact finite capacity checks from the same source, not an asymptotic replacement of a rank condition.

An explicit sufficient integer bound for this q and parity is the maximum of B_pl and the ceilings of:
    [4e0 T+a q(2P+q)]/(2p4),
    [4e0 Hmin+p4+4n(P+q)]/2,
    [4(A f+1)+a q]/2,
    [4(g+1)+a q]/2.
Take the next integer of the required parity at or above this maximum. Each inequality was made only stronger by dropping a nonnegative term when solving the affine conditions above. All persist monotonically along this parity. This is a true effective odd-a small-gap threshold, with no numeric tangent calculation. The exact arithmetic replay independently checks the literal floor, oriented values, both rounded chain pair capacities and selected-label bound at the threshold and two later.

## 5. Even a: certify a finite bounded-h reserve schedule, not just its eventual assertion

Let a=2n≥8, A=n≥4, P=a−2, d=n−2. On this integer small-gap plateau
    r=nb+h,       h=ceil(n q/2)−1≥1,
    E=nq−h≥1,    K=nP+E,
    F=(n+1)P,     beta=K−P−q,
    w=c−K=b−beta, z=b−h.
Here h,E,K are exact CONSTANTS for the gap. In particular this is the bounded positive-h case of the accepted source AOP-2-BoundedIntegerApproach-InternalReserveBulkClusters-And-ColoredTail-ActualFloor, with the literal identities Δ=zE−h(w+F)≥0 and c=b+P+q. That source's mathematical construction was accepted; its beginning only states sufficiently large. To make it effective, below is a direct safe finite reading of its §3–8 count proof. It does not assume that the earlier dispatch planning ledger's unreviewed thresholds alone prove rank.

Set
    T0=max(E,F), W=(T0+1)E, N=ceil(h(W+F)/E),
    Cap=3(n−1), PRE=W+(n−1)N+3NE,
    S0=Cap+3+PRE,
    Qmin=max(4,(n+2)N+1),
    Pmin=max(N+W+3NE+h+1, N+PRE+(h+E)S0+1, N+1).
Define the even small-gap threshold as the maximum of
    B_pl, 2K, h+2Pmin, beta+E(T0+Qmin),
    ceil(((n−1)h+Cap·N+|beta|+1)/(n−2)),
    ceil(((2d+2)K+|h+beta|)/(n−1)).
These are explicit integer operations, not a limit or search for a seed. For every b at or above this value, consider the source's exact construction:
    Q_bulk=floor(w/E)−T0,
    w_tail=w−E Q_bulk,
    N_tail=ceil[h(w_tail+F)/E],
    actual packet count pcount=floor(z/2).
Then Q_bulk≥Qmin, T0E≤w_tail<W, N_tail≤N, N_tail≥hF, h Q_bulk+N_tail≤z. The last is precisely the actual floor budget. The low packets of sizes2 or3 are possible (n=A so M0=ceil((n−1)/(d+1))+1=2). Select N_tail distinct tail packets and hQ_bulk bulk donors; distribute bulk donors cyclically by packet across Q_bulk clusters, each h donors in distinct packets, since Q_bulk≥4 and each packet size≤3. Designate hF tail donors for literal slots as in the source.

The following exact finite sufficient checks replace the source's phrases "enough" and "eventually" in the reserve schedule:
1. Tail reserve labels: choose w_tail≤W in distinct ordinary packets outside all tail packets, since pcount≥N+W+3NE+h+1.
2. Saturate the selected-root quotas of each nondedicated tail donor (n−1 special labels). Put each into globally distinct bulk clusters with no donor in any tail packet. There are at most 3N clusters containing any such donor and at most (n−1)N special labels. Q_bulk≥(n+2)N+1 suffices. No reserve label in a dedicated packet.
3. For every cluster containing a bulk donor in any tail packet (at most 3N such clusters), choose all its E reserve labels in mutually distinct fresh ordinary packets outside tail and its own h donor packets; also avoid all previously used packets. The budget pcount≥N+W+3NE+h+1 suffices even for this stronger global freshness.
4. For remaining regular flow, ordinary packets' total physical capacity strictly exceeds w because (n−1)z−Cap·N>w from the displayed b bound. The earlier choices are legal and consume only their actual labels; subtracting earlier allocations from both available capacity and required assignments preserves the total cut. A packet forbids at most 3 donor clusters plus the at most PRE earlier allocated cluster incidences. Its capacity is ≤Cap. Thus for any subset S of remaining clusters with |S|≥S0, every available packet's capacity can be fully utilized by distinct admissible edges, so total capacity covers the subset demand. If |S|<S0, choose packets outside N tail packets, all PRE previously used packets, and all donor packets of S (≤h S0). The pcount bound ensures at least E S0 such clean packets. Each can supply one label to a distinct allowable cluster edge and therefore the effective Hall cut suffices. This is exactly the finite integral capacity-flow argument of the source, now with explicit integer margins. All reserve labels are actual distinct nonprivate positions, at most n−1 per low group, no cluster's own donor packet used, at most one cluster label per packet.

The remaining source-specific color/literal steps have their exact count hypotheses automatically: m0=floor(N_tail/h)≥T0, C_tail=ceil(w_tail/m0)≤E+1, and K−(d+1)≥E+1 since nP≥d+2. Complete bipartite Hall for tail donor-color slots uses individual demand hℓ≤N_tail and total N_tail E−hF≥h w_tail. These are exact from the donor counts, with literal color coordinates kept separate. The tail packet external rows were made distinct from all tail packets and tail colored rows by steps1–3. Bulk localization, actual scalar/X packet rank, private pole literal rows and nonempty-open intersections are those of the already accepted source. Finally c≥2K by the bound, and the actual common quotient restriction onto the w selected reserve rows is valid because
    r−w=(n−1)b+h+beta ≥ (2d+2)K.
All required dimension/rank *hypotheses* of that source now hold at finite integer widths via these counts. This is a constructive proof of an effective sufficient threshold using the existing actual geometry, not an independent replacement of its tangent rank proof by counts.

## 6. Envelope and reproducible arithmetic results

Define B_near(a) to be max(B_short, B_sq, 400a, all even-gap thresholds q=1…25 or all odd-gap thresholds q=1…25/p0=0,1). For b≥B_near(a), split c=b, strict short/diagonal, q=1…25, or strict t≥26. All four were just proved with their separate actual source theorems. This exhausts precisely b≤c<2b, no claim for c≥2b. The strict upper source is consumed separately for each strict interval; square uppers were separately specified in §2.

verify_near_effective.mjs uses BigInt exact integer arithmetic. It emits:
* thresholds.tsv with B_near for each a and component bounds;
* details.tsv with all 5,775 explicit small-gap/parity thresholds;
* summary.json with the largest envelope boundary.
It independently checks the literal floor and all the finite arithmetic/schedule inequalities at the bound and the next parity-consistent width. Their persistence beyond is analytic as above: all threshold inequalities linear/monotone on the plateau, and the exact bounded remainder/rounded donor estimates were proven for all b, not merely tested at sample widths. There is no Gaussian elimination, tangent scan, or counting an interval as newly solved. Run:
    node verify_near_effective.mjs > summary.json
    node verify_near_effective.mjs --thresholds > thresholds.tsv
    node verify_near_effective.mjs --details > details.tsv
    sha256sum -c SHA256SUMS

Replay passed all 5,775 cases. Examples B_near(7)=33075, (8)=81749733, (9)=65988, (10)=196350086, (159)=1453332663, (160)=157915943726283. The largest odd bound occurs at a159; the overall maximum occurs at a160. These conservative values are enormous because the even bounded-h packet proof uses deliberate room for dense reservation and Hall; an exhaustive rank scan of this envelope is emphatically NOT a recommended method. Use the earlier sharper exact gates and continue actual mathematical simplification within it. This result gives an effective finite near-balanced reduction (as opposed to non-effective compactness alone), not exact residual size or completed proof.

## Immutable source and acceptance record

All following source paths relative to AOP/Research/2026-12-29 at immutable 4eea452d770d5cd52fc29847ee5d939fe6123307 unless otherwise noted.

* AOP-ThreeFactor-FixedMin7To160-AllAspect-EventualClassification-FiniteResidual-Synthesis.md, blob 41e7a1851d9b03364137c3b625a583d71dac9850 (CP0586, prior independently accepted eventual reduction).
* AOP-ThreeFactor-ShortV3-ExactQuarterGrid-CubicFloorCorollary.md blob 9f4213bf812dade0e982f526270ee91a36e7f763; V3 actual geometry audit cp0286 e6461a0d232220efea3eb68813139a342f2be6db. 
* Wide signed long-third exact scope a≥7,b≥400a,t≥26,c<2b: independent audit checkpoint-0105-general-plateau-and-ternary/AOP-Arbitrary-MinAxis-LongThird-Independent-Audit-20261230.md at 9be49c3d8b67abdd13312263b151df1b52055cf6, blob 637bedafc40f5a6efff17cf423be7d04efc374aa (direct readback).
* AOP-2-HalfNearSquare-PositiveBoundedF-SelectedLabelDominance-DualArrow-ActualLiteralShift.md blob 129f32d240a4c7d54768c5340930eab958e6b0f5; AOP-2-HalfNearSquare-DualArrow-ChainPacking-NoPerChainRoundingLoss-Addendum.md blob cd34c84100791249e38c41825e467f036e9d4dbc (both independent root PASS documented in CP0586).
* AOP-2-BoundedIntegerApproach-InternalReserveBulkClusters-And-ColoredTail-ActualFloor.md blob 7318b82cb5b7da7d8443530bd1431e0129517362 (CP0478 actual bounded-h source, accepted by root as documented in dispatch and CP0586; explicit finite sufficient schedule margins separately proved here).
* Square even lower AOP-2-General-Even-Square-Floor-Actual-Paired-Strip-Independence.md blob e971c94ed7e1fd5f95e689c01aae04ce84f62313. Square odd even-width actual lower and upper AOP-2-General-Odd-Square-Even-Width-Floor-Minimal-Receiver-Cokernel.md and AOP-2-General-Odd-Square-Even-Width-Special-Polynomial-Ceiling.md blob 4c9524d51edf4c4de026d5c4d59d3904a977b8fb; prior independent audit AOP-OddSquare-EvenWidth-Floor-MinimalReceiver-Root-Audit.md blob d04cdfeb79e5537462a381611d25219287368352. Square odd-width AOP-2-General-Odd-Square-Odd-Width-Polynomial-Floor-And-Special-Ceiling.md blob 7fb5187cdf9c73e175a105394c966d6bbaf1df62; separate a7 AOP-2-A7-Odd-Square-Odd-Width-Special-Cross-Corollary.md blob d4957740d131cd8db92d83de45a2495a6408e751; independent audit AOP-OddSquare-OddWidth-Polynomial-And-A7-Root-Audit.md blob 17ab87362071f999ebe6213e1a5a51c8c55a0a23.
* Separate inherited mathematical strict upper (not square): Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/PROOF.md at bc1d81d8fc7d682cf829aa767a37f898dbeffad2, blob c417bef05942554261e183926dcbf85f7bf0e59d. Prior even-square upper as separately described in §2.
* AOP original: https://arxiv.org/abs/math/0607191; Friedland generic rank: https://arxiv.org/abs/0805.3777. No external source is claimed to prove this combined effective envelope. No H3 or Lean action.
