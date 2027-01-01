# Odd near-balanced effective envelope: accepted multi-bridge physical gates, explicit arithmetic synthesis

2027-01-01 JST. This note improves only the odd-a, fixed positive long gap part of CP0787's explicit near-balanced envelope. It uses previously independently accepted actual mixed literal pooling and multi-bridge theorems; it does NOT assert a new geometric rank proof. Relative to CP0787 the EVEN threshold routine, all square/short/wide thresholds, and the separate upper dependencies are unchanged. The earlier new even pooled candidate is a SEPARATE result, not assumed here. All old tables remain valid and separately retained.

## 1. Precise source scope fixed BEFORE the new arithmetic

At immutable research/aop-global-20261229 commit 4eea452d770d5cd52fc29847ee5d939fe6123307, direct readback of the following checkpoint original proofs AND their independent mathematical audits reports PASS, with no global cutoff or Lean asserted:

* CP0662: AOP-HalfNearSquare-PositiveF-TwoExtra-PureSpare-LiteralPairPooling-ExactCapacity.md blob 9b8eecb8b4b733dd1e232b76c0d89c10077c1128, Audit0662.md blob 988e3a8bdbdc02a23cdea5b660936e4341d977cc. Actual positive bounded f, A=n+1, n≥3, TWO extra donors pooling literal label capacities including actual shared X and distinct high target coefficients. Pair target count H≥max(4,ceil(C/(n+1))), H(C+F)≤2E, EF≥C(C+F), inherited moment/low/selected-label gates. A singleton uses old dual-arrow chain packing. 
* CP0663: AOP-HalfDensity-PositiveF-TwoExtra-PureSpare-BundlePooling-GeneralAAtLeastNPlus1.md blob b889c1e06d032d77eb90609385a788f9e9ed1917, Audit0663.md blob 7cc2fcf24462ba1f75f0796b03e161c0a53ff34e. General A≥n+1, R=A−n, bundle pooling with allowance B0=3(R−1); here R=1, so B0=0. Actual pair physical rank, not arbitrary free high columns.
* CP0677: AOP-HalfDensity-PositiveF-VariableEvenClusters-MultiBridge-ActualIndividualLabels.md blob a95d3c14bc6739617ecde1ccd104080e99314ce8, Audit0677.md blob 34f6d8c96ba325bc4010383872f06c17c9a806cd. Actual groups of 2m extra donors, m≥2, 2m<P (selected-label dimension gate), integer high target count H, literal bridge label runs and actual adjacent bridge rank. Original exact minimum/individual/common budgets. No larger selected groups silently assumed.
* CP0736: AOP-HalfDensity-PositiveF-MultiBridge-TwoColor-ActualReserveReuse.md blob 8b5b6a2af894118a82d016ac48cc8bab1bcb1aca, Audit0736.md blob f62a2d6060b0ba885b53d297743964d979b7ec4a. Two-color bridge reserve reuse valid for m≥3 with consecutive runs and retained individual/group gates; no per-label independent fake scalar coefficients. Original globally distinct reserve condition remains an allowed OR.
* CP0739: AOP-HalfDensity-PositiveF-MultiBridge-OppositeBoundary-DoubleReserve.md blob cc9f70a8ee3e8215351e12d8177b4026fca2223b and AOP-HalfDensity-PositiveF-DoubleBridge-GreedyWrap-SmallerUniformBudget.md blob 7e49c80356d436b5a6c919170f9d5a07d2608f6b, Audit0739.md blob be423b29d66cc6dc11b6fe3afab124cab9069897. Physical doubled opposite-boundary pairs with true shared N and exact cost, and uniform greedy modulo-wrap budget (no false monotonicity of run costs). Retain OLD conservative individual minimum and common-index reserve gates or separate accepted refinements. 

All paths above lie in AOP/Research/2026-12-29/Checkpoints/<number>/ at the pinned commit. We consume these exact already accepted mathematical sources with their physical chart and dominance dependencies, not manuscript titles as sufficient rank evidence. We do not use the unrelated all-high arbitrary-size grouping routes; in particular we respect the original strict selected size 2m<P. This note only evaluates their finite gates on the original near-square odd positive-f parity plateau.

## 2. Exact literal parity affine parameters (unchanged from CP0787)

Let sorted a=2n+1≥7, A=n+1, R=A−n=1, P=a−2=2n−1, g=nP, F=(n+1)P. The two widths are b<c=b+P+q, q integer 1,…,25. For parity p0 of b take tau4∈{1,2,3,4} with tau4≡2a p0+a q mod4 (choose4 for residue0). Put D=2b+2P+q. The exact real rank is
    R*=a b/2+a q/4−a q(2P+q)/(4D).
At b≥B_pl as in CP0787 the positive correction is strictly <1/4, hence the actual floor is r=(2ab+aq−tau4)/4 on that parity. Orient b'=c and c'=b, just as the positive-half physical source. Then
    h=(2b+a q−tau4−4n(P+q))/4, K=(2b−a q+tau4)/4,
    f=(a q−tau4)/2>0, E=K−g, w=K+f, C=g+f, T=C+F,
    e0=T+tau4,
    Delta=abc−rD=(tau4 D−a q(2P+q))/4=e0 E−h T.
These are literal oriented chart identities (not asymptotic density substitutions). C,F,e0,tau4 are fixed by a,q,parity. K,E,h,Delta grow affinely with b along that parity. K>A f (strict), E>0, e0≥2, w≥K are the unchanged original moment/right/positive gates.

## 3. Exact old accepted group capacities in these R=1 parameters

Write s0=n+1. A group of size S of extra low donors will be one of: singleton S=1, pair S=2, or an even 2m with m≥2 and 2m<P. It has capacity for an integer number H of actual high targets, with one dedicated low donor per target, and H in its stated integer interval. Its selected-data/dominance and low packet geometry are those of the source.

**Singleton (S=1)**: Hmin=max(2,ceil(C/s0)), B_S=0, H T≤E. Use the old dual-arrow exact chain pooling; (n+1)H≥C ensures no per-chain pair loss. Since H T≤E with F>0, also H≤floor(E/C). It will be attached ONLY for selected-data and low rank to one pair (size3<P), not pooled geometrically with other bridges.

**Pair (S=2)**: Hmin=max(4,ceil(C/s0)), B_S=0, H T≤2E. This is the accepted CP0662 R=1 exact pair gate. Also EF≥CT ensures each balanced moment count D_j≤floor(E/C); D_j≥2 by H≥4. Both exact moment/low/selected data and literal pool conditions of CP0662 apply.

**Larger group S=2m, m≥2, 2m<P**: retain the conservative individual allowance B1=2s0 (here B0=0) and
    Lmin=2s0+max(2s0,C), Hmin=max(4m,ceil(m Lmin/s0)).
The accepted CP0739 uniform doubled-bridge modulo-wrap budget (specialized R=1) is
    B_S=(m−1)(P+s0−2)+2.
Require H T≤S E−B_S, and the original conservative individual-minimum gate
    2 E F≥ (C+B1+P Lmin) T.
Indeed the balanced true moment target counts H_i=floor/ceil(H/m) are at most 2E/T+1, and
    2E−C H_i ≥ 2EF/T−C ≥ B1+P Lmin.
Thus each individual pair's minimum literal run is feasible even at the largest boundary-tail/prefix cost, paying the previous conservative B1; the new greedy budget is used ONLY for the aggregate. H s0≥m Lmin ensures the total number of actual literal labels supports all minimum runs. H≥4m gives every moment donor D_j≥2. Also each D_j≤E/T+1 by the two nested balanced allocations and H T≤2m E. The additional common EF≥CT implies D_j≤E/C, hence the true moment chains exist. 

For actual common-prefix bridge reserve use E F≥(C+Rreserve)T with
    Rreserve=min(m−1,4) s0 n.
If m−1≤4 this is the original CP0677 globally distinct bridge-reserve gate, since A−1=n. Otherwise use CP0736 two-color palette reuse gate (m≥3). The latter applies to the same consecutive true label runs of length≥Lmin≥2s0; split targets touch only two adjacent physical pairs and their spare coefficients vanish on other pairs. Either is an accepted exact OR. The individual gate, minimum and selected size limit are still retained from CP0677, and the CP0739 physical doubled bridge proof with its modulo-wrap budget is applied only under these same actual prior gates. No assertion that merely having an aggregate row count permits arbitrary mixed literal allocation.

Selected-data bound is satisfied for each modern group: q_sel=a H+n S ≤ S K/P <K because S<P, H T≤S E and T≥aP. For a singleton attached to one pair, the pair and singleton retain their separate capacities and disjoint literal allocations; the combined selected size3 obeys q_sel≤3K/P<K. The common physical scalar/quotient open and low rank are exactly those of the accepted source. The proof requires no independent N per physical label and no selected group larger than its allowed size.

## 4. Partition e0 extras and derive an explicit sufficient width

Two choices suffice and are both checked:
1. pair-only grouping (maximum m=1);
2. maximal even grouping (maximum m=(P−1)/2=n−1).
If e0 is odd take one pair and one singleton first (singleton attached to that pair for low/selected data); the remaining extras are even. Take as many maximum even groups as possible, and one even remainder group if nonzero. If e0 is even do this directly. Every group is thus permitted (including a remainder pair). The number of groups of each size is computed by quotient and remainder, not scanning all target assignments or a gigantic width range.

For this group multiset define for a group S its integer capacity
    cap_S=floor((S E−B_S)/T).
Let G be the number of groups, Bsum=Σ B_S, Hsum=Σ Hmin_S, with multiplicities. From e0 E=hT+Delta we obtain
    Σ cap_S ≥ (e0 E−Bsum)/T−G ≥ h
whenever Delta≥G T+Bsum. Thus all actual integer high targets can be distributed among the groups if h≥Hsum and each cap_S≥Hmin_S. Greedily increase the prescribed minima up to capacities, distribute physical target label groups afterward. This is exactly the previous actual same-sign grouping argument; no fractional donor or target counts are introduced.

The required minima and common/individual E gates are fixed integer thresholds:
    Emin=max(1,ceil(C T/F),
             all ceil((Hmin_S T+B_S)/S),
             for S=2m≥4: ceil((C+B1+P Lmin)*T/(2F)),
                              ceil((C+min(m−1,4)s0 n)*T/F)).
All are positive constants on each a,q,parity. A single sufficient bound is b≥max of the CP0787 B_pl and the ceilings of
    [4(G T+Bsum)+a q(2P+q)]/(2 tau4),
    [4 Hsum+tau4+4n(P+q)]/2,
    [4(A f+1)+a q]/2,
    [4(g+Emin)+a q]/2.
Take the next integer of the specified parity at or above that maximum. Each inequality is the conservative direct rearrangement of the affine Delta,h,K,E lower requirements in §2 (a nonnegative term was dropped in the favorable direction where applicable). They hold monotonically for every larger b on that parity. The capacity-floor inequality then supplies an INTEGER target allocation for all such b, with its per-group min, donor, moment and physical reserve gates verified. No width-by-width trial and no unproved selected-data size extrapolation.

For each odd-a small gap take the MINIMUM of the three separately sufficient bounds: old CP0787-single-extra dual-arrow bound, new pair-only bound, new maximum-even-group bound. Taking the minimum chooses one complete accepted path, not mixing unproved subpieces. At any b beyond the chosen bound of its parity the corresponding path gives actual true floor. These are new explicit affine inequalities evaluating previously accepted actual geometry, not a newly claimed geometric theorem.

## 5. Whole envelope, unchanged other cases, replay

For 7≤a≤160 and b≤c<2b retain all other CP0787 source conditions verbatim: true V3 short/diagonal floor, actual wide strict t=c−L≥26 and b≥400a, even/odd square lower proofs and their separate square uppers (including a7 odd-width special). In particular the EVEN small-gap threshold routine is EXACTLY CP0787's old one; the separate proposed even pooled improvements are not consumed here. The only changed routine in this file is odd small positive gap q=1,…,25. For every b≥the new component maximum, these cases exhaust the wedge (c=2b still separate). Strict b<c uses the same prior pinned mathematical PAPER ceiling, not a new independent re-audit or Lean. Both critical ranks established from their respective sources then give all ranks by deletion/append; perfect case also allowed wherever applicable. No completion percentage, no all-three-factor closure of the finite envelope.

verify_near_odd_bridge.mjs runs BigInt exact arithmetic for all 5775 original parity/gap rows, with multiplicities of group sizes (not enumerating all H assignments). At the candidate threshold and its next parity-consistent width it independently checks the actual literal floor, oriented identities, all individual/common E gates, literal selected-label bound, group min and capacity, extrema of balanced moment counts, attached singleton selected size, and aggregate integer-capacity coverage. Because the affine lower conditions persist, the proof is not a sample-at-boundary heuristic. It also verifies the old CP0787 bound; the chosen minimum is used for the new threshold table. No tangent-rank matrix evaluation and no enormous finite format scan.

The odd maximum drops from 1,453,332,663 (a159) to 16,358,425 (a159), roughly factor89. Selected odd examples: a7 33,075→11,411; a9 65,988→16,164; a11→23,395; a13→30,576; a49→641,424; a99→4,303,405. The EVEN CP0787 maximum stays 157,915,943,726,283 in this standalone output; do not interpret that as failure of the separately stored even pooling work. All old other component thresholds remain unchanged. These are sufficient containing boxes, not exact true residual counts. Literature-known cubic and perfect quasi-cubic exclusions and all other independently accepted finite gates remain applicable inside them.

Reproduce:
    node verify_near_odd_bridge.mjs > summary.json
    node verify_near_odd_bridge.mjs --thresholds > thresholds.tsv
    node verify_near_odd_bridge.mjs --details > details.tsv
    python compare_old_thresholds.py OLD_CP0787_DIR THIS_DIR > comparison.log
    sha256sum -c SHA256SUMS
Previous table and files remain intact.

## 6. Exact dependencies/provenance

* CP0787 previous effective near-balanced envelope, immutable Git c324582d402e3fdeb1e1a1fc5bd0d7812fe7fc08, AOP/Research/2026-12-29/Checkpoints/0787/PROOF.md SHA256 a6d4ea38d9d48ba436102badf7d2940ab80cc2f7a2a2c925222253645d6e943c, old verify_near_effective.mjs SHA256 d4d22886ff5af11ed02df1161705a3d5533ab7399b4904bf0ca86cc3081d4025. CP0586 and all separate square/short/wide references retained verbatim therein.
* All physical grouping proofs and root audits directly read at pinned 4eea452d770d5cd52fc29847ee5d939fe6123307 as itemized in §1. No new mathematical geometry is implied by the arithmetic threshold construction.
* Strict ceiling dependency stays the prior V24 actual mathematical PAPER, bc1d81d8fc7d682cf829aa767a37f898dbeffad2, Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/PROOF.md, blob c417bef05942554261e183926dcbf85f7bf0e59d. No H3 modifications or Lean verification.
