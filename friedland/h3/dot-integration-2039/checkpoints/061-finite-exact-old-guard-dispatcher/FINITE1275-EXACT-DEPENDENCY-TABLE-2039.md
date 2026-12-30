# H3 finite1275: exact dependencies, proof status, and shortest remaining dispatch

Snapshot at 2026-12-30 ~22:45 JST, user-pinned base commit
`8fccd8dbf809e229803356871aaefe781f19d3f8`, branch
`research/h3-recovery-20261230`, archive U2-2039. This is a dependency audit
and plan. It is **not** a proof of FA, FB, or unconditional H3. No enumeration
counts here are exact true residual counts. Claude owns originalSecond/U2.
V24 source read-only SHA256
`786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7`.
All paths below relative to the restored workspace; line numbers refer to exact
current source versions at this snapshot.

## 1. Exact target, no scope substitution

`RectangularH3.Reduction980.finite1275` is literally the conjunction of
`RectangularH3.Backwards107.YearEnd.Box193` on
`PFA := box1160 done1275 (box1160 done1161 pendingFA)` and
`PFB := box1160 done1275 (box1160 done1161 pendingFB)`.
The older `pendingFA = box1127 (beyond Unified109.finiteA)`;
`pendingFB = box1127 (beyond (Charge101.unmetBox Unified93.fb))`
(V24Box1139.lean:29–30). `box1127 S a b r = S a b r ∧ ¬paid1127 a b cH`
(V24Trim1127.lean:24). `box1160 P S a b r = S a b r ∧ ¬P a b cH`
(Final1160.lean:29). Here `cH=smallRankHigh0225 a b r`, NOT arbitrary c.

Every proof of Box193 B takes, unchanged:
`B a b r`, `literalFiniteWindow0031 a b r`, `Q193 a b r`,
`Nat.gcd a r≤2 → ¬mixedCollisionShortHit1225 a b cH`,
`¬rosterOneMarkedHit0031 a b cH`, `¬rosterEitherMarkedHit1007 a b cH`,
`¬rosterAnyMarkLongHit1019 a b cH`, and concludes `GridSpan a b cH r`.
The exact literal type was read, replayed with kernel checking of complete
type/value dependencies, and audited after import; no guard was recreated.
`direct_rank_top_window0711` supplies `Strict a b cH` and
`expected a b cH=r`; original window gives `L+5≤cH`, `3b<ab-r`,
plus all original constraints. `area1118` proves 2r>ab. FA true width
13≤a≤24,b≤64,r≤931. FB true width 25≤a≤47,b<4a,b≤187,r≤5556.
The F objects are accepted exact raw provider types, not assumed axioms.

## 2. Accepted official finite endpoint and old exclusions

| Source/declaration | Exact role / premises | Status at snapshot |
|---|---|---|
| BoxAA1275.lean:7,17–19; Final1160.lean:29–31,44–57 | done1275, exact finite1275, box1160, valid1160, trim1160. A paid predicate must establish GridSpan a b c (expected a b c) from Strict, edge and paid. | Exact original selected finite core strict/K/type PASS. |
| Finite1118.lean:30–45,47–76 | widths1118, boxBase1118; optional broad payA1118 (all FA scalar caps), payTop1118 (FB c≥2L−5), payMid1118 (FB 5≤c−L≤L−6) imply Box193 by budget1118. | Original accepted connector. Three broad pay premises NOT proved. Prefer narrow box, not broad all-SpanAt obligation. |
| FAGuard2039.lean:12–51,66–91 | exact fa_not_done2039: a≥13, a≤b, E>3b ⇒ ¬done1275; true FA cap. Active1275 cut irrelevant to both actual high windows. | strict/K/type all PASS 5 theorems, exact original body/import-only adapter. |
| FinitePortNarrow2039.lean:10–34,41–81 | box193_of_guardedSpan preserves every guard and uses rank equality, grid_of_complex; FA_pre1275_iff, FB_pre1275_iff; finite1275_iff_previous; finite1275_intro. | strict/K/type all PASS 11 theorems. No old Box193 proof assumed. |
| Final1160.lean:12–18 + Final1161.lean:10–15,25 | done1161 includes extra1160 (acceptsV and literal rows∉last3) and wide1161 (∃ e,j,t,z original checkPlan=true). A positive old code is already forbidden by actual pre1275 scope. | Actual definitions strict/K selected core PASS; source-only precise projected old exclusions FiniteOldGuard2039 below. |
| FAOldFlowGuard2039.lean:15–21,25–30 | actual beyond ancestry implies no Checked42.sharedPay; positive actual TwoLite40.accept is a disjunct. Can avoid importing Two38 geometry or proving its defeq by certifying actual TwoLite40.accept directly. | Existing source-only; exact predicates already selected in accepted F; new source-only FiniteOldGuard2039.lean:13–27 uses same projection. 5471 numerical old matches require actual arithmetic witnesses. |
| HigherAAUse.lean:11–17; HigherAABox.lean:8–22; BoxAA1315.lean:8–15 | activeHigherAA requires a=7 or8 (also b≥25000); mid1293=covers1292; new1314 only a=5/6/7. These are disjoint from both a≥13 boxes. | Actual range exclusion dot_no_covers1292_of_ge13 and dot_no_new1314_of_ge13 strict/K PASS in root's DotFiniteCutGate2039. Source exact activeHigherAA scope clear. No need import PayAA1314, JoinV1306 or 1315 to close F1275. No claim those whole later U2 joins accepted. |

Accepted object anchors:
`SelectedActualFiniteCore2039.olean` SHA
3b491adc368b20f6ec6eb5bfbfc85b4bb49083de6dd2fea32236776effde060f;
`FAGuard2039.olean` SHA
cc52734f88b4e0abcb5146ae0c870de0142420ce08f5d56954e863c65c568cd4;
`FinitePortNarrow2039.olean` SHA
097f846fc48e8810d51872b49492e8d9b834357b2dd5759f15888df044fd7ff3.
All source/raw/provider/strict/independent K/import type logs sealed in
`h3-dot-integration-verified/selected-finite-core-2039-v1/H3_2039_SelectedFiniteAdapter_accepted.zip`
SHA d3cb7e865bf0cb29d9d0875aac670041d7c60c0f7eecee90f6628f8ebb4abf18.

## 3. Reuse exact DP and Plan branches, don't double-pay historical cuts

| Branch/source | Exact premises and conclusion | Status / missing proof |
|---|---|---|
| Proof38 DPSound29.lean:121–122, DPRapid29.lean:33, actual original DP29.fastGrid | `fast a b c k w=true → GridSpan a b c (expected a b c)`. The paid adapter additionally requires 13≤a and 2≤k≤4 and existential actual w. | Archived original source/provider exact. Direct selected replay found private normalization collision, NOT mathematical failure. Four's actual staged replay pending; exact DAG 2632 new nodes across 2613/7/12, verified combinatorial partition and diagnostic two-stage K. No current actual DP cut until staged K/type and adapter pass. |
| restore-custody/FBDP29TrimSelectedSymbolic2039.lean, FAFB_DP29SpecializeSelectedSymbolic2039.lean:10–30 | actual validFB_DP29, trimFB/FA1275_DP29, trimFinite1275_BothDP29 preserving every old guard. | Source-only at snapshot, pending actual DP core. Positive scalar candidate rosters (e.g. 8587 FA) are not true residual count/closure. |
| V24 §8.16 line4208; Tables1153.lean:11–16,28–53; FBHallActualMiniPlan.lean:11–26 | `plan_of_hall_rows : HallRows a j E o q p u v → RectangularH3.Upper.Move.Plan a b j q` through balanced real U,V and actual everyOutput. | Actual original mini 9 declarations/133 imported names selected strict/K/type PASS; HallRows adapter actual strict/K/type PASS. See `h3-dot-fb-window/PLAN-MINI-FINAL-PASS.txt`. No GridSpan. |
| Wide1151.lean:76–90 allPlanV; FBHallActualCountPlan.lean:32–46 | Needs 7≤a≤b, edge, L≤E, 2≤j,j+1<a, length/room; ∑q=E+j+1, positive q, original Plan; mass E≤(j+1)(L−j), t≤j, terminal, actual scanV=true. Concludes actual GridSpan. | Actual full selected raw 1287 declarations/74 providers not replayed; physical bank closure and actual adapter pending. Avoid if same input already excluded by old checkPlan. |
| FBHallExistingVerifier.lean:38–45,132–170; Plan1158.lean:11–18; Final1161.lean:11 | From actual HallRows/firstPlan at output0, exact byte bounds <256 and row-major membership, build Q,P,U,V satisfying old verifies; add exact numeric room/mass/terminal and scanV to old checkPlan. | Source-only encoder/actual bridge pending. If actual positive checkPlan, no allPlanV replay needed because current original pre1275 scope forbids it. This checks old unknown planning positives, NOT new true residual payment. |
| FiniteOldGuard2039.lean:29–54 | Exact old done1161 nonhit projected to checkPlan, acceptsV, rows except last3; only selected raw definitions needed. | Source-only tiny verification approved after DP; no geometry claim. |

## 4. FA V24 physical plan branch: what remains

See `h3-dot-fa-window/FA-WINDOW-2039-LEDGER.md`, V24 §§7.78–84
(lines3763–3948: lemmas7.33/34/35/38), Appendix S.2 lines10619+,
S.4 lines10686+, high §§7.63–65 lines3488–3533, Q.1/Q.2 lines10262+,
10387+, R.1/R.4/R.5 lines10440+,10579+,10593+.

| Source | Exact premises/conclusion and required missing node | Status |
|---|---|---|
| Packet34Arith2039.lean:35,60; Capacity2039:16; Arms2039:21,39,61–91 | Original variable-main/tail piece payments, capacity monotonicity and actual per-position arm weights. Need actual per-owner/receiver selection, not just sums. | strict/type/K accepted arithmetic. |
| SignedSeat2039.lean:17–50 | Signed demand, flexible seat constraints, exact outside subset injection; 0≤C−s−D≤N−s. No truncation negative demand. | strict/type/K accepted arithmetic. Geometry to actual rows unresolved. |
| FAHallNative2039.lean:18,47,62,74; FAOldFlowGuard2039:25–30 | old HallTwoNative implies old Flow/Two38 gate under stated old constraints. Old gate itself already forbidden if actual TwoLite40 certified. | source-only, no need duplicate geometry for old positives. |
| FAV24ActualCofactorGridDiag2039.lean:12–37 | literal owner/next no-fix, real cofactor indices/consistent ownership, group center injection, exact exponent support order; **ONE actual** baseline/div0/packetLead concatenation surjective ⇒ GridSpan. | accepted actual strict/K/type physical limit theorem. Surjectivity/witness not supplied generically. |
| FAV24RawSeatChain2039.lean:116–135; FAV24ReceiverRank2039.lean:53–64 | exact compatible per-stage SlotRecipe, actual marks, count/cap/size, RawSeatState/start; output exact quotient and Spark plus stacked true raw Y rows. Receiver span from actual X→T kills, split Q, true seat Z, rank(Y*P), actual boxes in T range. | accepted actual helper theorems. Must construct data from integer Packet34Plan; no independent abstract supplies. |
| FAV24CommonGrid2039.lean:32–56 | same fixed physical combinatorial plan, actual exponent/support orders, each receiver separate actual Y,Z witness; common polynomial nonzero opens then one actual GridSpan. | Source-only at snapshot (FA lead compiling); remaining true local witness assembly and exact common source. |
| FAV24ReceiverPlanWitness2039.lean:40, PhysicalRecipe2039.lean:23, BaselineKernel/PhysicalArmCounts/SeatLifts etc. | connect real variable packet arithmetic to actual support, local row spans, baseline quotient, receiver seats; construct witness per receiver. | source-only/in progress. |
| QExactReject2039.lean:41,63,66, QConvexAdapter2039.lean:14–31 | verified exact integer reject given actual necessary (49),(50), cost, dim/arm bounds etc; two literal fallback k5,t4 checks. | actual arithmetic strict/type/K PASS. No geometry supplies necessary inequalities for each actual marked configuration. |
| QRWidthFirst2039 etc; QROriginalWeakRows2039.lean:135–167,211; QROriginalNumericalOrbit2039.lean:30,50,86 | real specified-mark ordered-pair records→physical weak B2, not stronger common-dx native bank. Need all relevant actual pair kernels/records, common parameter chart and actual §7.64–65→original rank exclusion, then actual grid. | local math constructions reported 607/791; remaining184 at ledger snapshot +2 original special configurations. Generated local certificates/source-only, NOT all verified. |
| V24 R.5/S.4 exact old groups (remaining673.csv/s4.csv) | direct M.2 and simultaneous irregular component geometric propagation, not just list rows. | pending actual geometric witness or formal exclusion, not certified full rows. |

The FA arithmetic ledger has 84,274 literal candidates, 10,580 before
paper Hall split at that snapshot, 8125 native,42 signed, 2,413 not Hall.
These are **planning supersets and route counts**, not true residuals, no
proof of membership or absence of original existential guard. All lower
local arithmetic helpers are required only insofar as actual non-old
remaining points satisfy their branch; do not claim a separate broad matrix
theorem is necessary just because paper proof uses it.

## 5. FB V24 last3 and remaining geometry

V24 §§7.63–65 lines3488–3533; Appendix V.4 lines12748–12906.
Original Final1160 excludes all 316 ordinary V.4 table rows. The three
unpaid table-row targets are (25,25,125;452), (25,25,124;451),
(27,27,154;545). These are **potential residuals**, not proven true
membership. Existing integer six_ok fails these three in the original
plan search; original geometric proof uses actual specified-mark records.

| Source | Exact premises/conclusion | Status / remaining |
|---|---|---|
| V24-LAST3-MATHEMATICAL-BRIDGE.md; v24_last3_original.json | literal original GF1009 generator and 19 ordered-pair tests; each local actual sender/receiver product radial rank, J/F and full local projected correction. Common marked chart and actual original bank required. | math/source and original 19 numeric tests; no whole bank accepted. |
| FBCertPair02... accepted complex; FBCertPair04FinalV2.lean:18–23,29–56 | actual J/F from original products, local quotient surjection, radial arms, SAME literal int coefficient augmentation, characteristic-zero exact lift (integer matrix modular theorem). | Actual pair02 and04 strict/K/type PASS, manifests in FB lead. Other 17 generated source-only under FB-AllPairs-V2-StageManifest.json. Not one final GridSpan. |
| FBOwnerPolynomialRowsV3, FBOwnerRowsInImagesV3, FBRoutedJointInjectiveV3 | actual owner product polynomial rows, images/subspace/routing conditions and joint injectivity; exact helper theorems. | strict/type/K accepted under stated hypotheses (FB-Owner-Joint-Verified-SHA256.json). Actual highJointBlock/strong50 input and common rational chart pending. |
| V24Six1132.use319 | actual specified six-mark bank/provider along with rank constraints supplies whole literal row GridSpan; original weak orbit B2 not silently substituted for common-dx stronger bank. | Exact original source, required common bank not proved. V.4 direct single witness attempt failed (method only), do not retry identical. |
| Other FB high/mid candidates | Exact old paid1127, acceptsV/checkPlan/DP29 plus any new true geometry must cover every original guard, not just three last3. | Full actual FB coverage not proved, candidate R4 and DP screen counts only planning. |

## 6. Minimal closure graph and executable next step

For each of FA/FB choose exact genuinely proved paid predicates
`PA, PB` (e.g. actual DP29 once accepted, genuine V24 grid witness
branches after their wrappers, verified literal GridSpan points).
For each prove
`valid1160 PA` and `valid1160 PB`, with no original guard weakening.
For actual exact pre1275 Box193 guards prove the arithmetic/disjunctive
coverage PA/PB. This is the missing **coverage theorem**, which must
exclude actual historical guards using the exact accepted original
predicates and pay every other literal combination with genuine rank.
Candidate JS/Python evaluations alone are not proof; unknown terms stay
unknown; use exact kernel-checked arithmetic cert/finite range theorem or
prove a broad stronger symbolic branch. Use real per-row rank equality
before converting a literal GridSpan proof to expected.

Source-only small `FiniteDispatch2039.lean`, SHA
9e8844c1dd61fed20f99d8eb087eeb11bb7e41789b6dbe850c135c17b4df3b60:
`validList2039` combines branch predicates; `GuardedCover2039` is
strictly the coverage implication with ALL Box193 guards; `box193_of_cover2039`
uses accepted exact trim1160; `FA_of_cover2039`, `FB_of_cover2039`,
`finite1275_of_cover2039` consume exact pre1275 covers and return official F.
`FiniteOldGuard2039.lean`, SHA
611489cbaad24ca49a7204a87ddc90e08de98f7091be0418842bacdab4c7ab3f:
direct historical nonhit projection no expensive old geometry import.
Both source only pending tiny actual strict/type/K slot after DP.
Neither substitutes a new residual definition or proves a cover.

The actual final integration after both proofs uses already archived
`RectangularH3.Unified269.exact1275`, `official1275`, `second1270`
(2039 JoinV1270.lean:356–end; already archived strict/K/type).
A whole F1275 proof reduces H3Exact/official H3 to originalSecond,
not unconditional H3 until Claude's actual originalSecond proof.
One finite port can be independently integrated without touching the other.
No new U2 cut or reproof is required. Heavy full official bridge raw
selection deferred until real input proofs; no resource-blind import.
