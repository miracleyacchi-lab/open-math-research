# 長方形H3 2026-12-23 13:02開始分
基準commit 2e4bcf3d14bbe7a3723ea73f9e46c32c0f7277b9、tree eee2e82a762a7e9c8ff486e3d4e9c396bd78ee70。研究branch research/rect-h3-global-lean-plan-20261219 のみ。
公式最終目標 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3 の無条件完全Lean証明、最終検証後Left to Solve提出。未完成の公式提出・PRは行わない。第4版、統合稿、V24、既受理原本を固定。

## 正準公式根
RectangularH3.Backwards107.official_after_fiveM18_1140 : H3Exact ↔ Ends scopeAfterFiveM181140。
P50 = scopeAfterFiveM181140。source eca4ad903998b8defe179a3e533cbb3e2eb696a119eb36e4ffc25785f2176bc1、native/fresh object 6fb85dc897c87b93314993f38795783a0b9392ca656f94327aef2c5ca1b38ef4、6875 main/11715 companions/frontier0。
Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)。
公式消費器 official_after_fiveM18_iff_direct_boxes1140 : H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFiveM181140) ∧ DirectFiniteRankBoxInputs0711 scopeAfterFiveM181140。
既受理 p50_direct_boxes_band_mixed_residual_iff1225 は右辺 ↔ DirectUnboundedBandResidual1225 (ScopeRankTopGuard0711 P50) ∧ DirectFiniteMixedResidual1140 P50。実H3Exactとの最終合成は未供給。
新singleton切断を目的化しない。既113cut維持、今回新公式cut 0。全称13葉全域閉鎖0。BAND91/mixedの前回実受理証明を再走しない。99 Valid・8396単位の全移植・Light8同形再走、中間非空性検査を停止。

## 実際に無条件で供給した領域と消費
C: RectangularH3.FiveM13Plan1225.grid_5_26_31_1225 : GridSpan 5 26 31 68。旧M10 175行の零標点追加実輸送＋実125行、3 role shard。厳格2.084秒/2572684 KiB、監査1.739秒、K5.887秒/2258948 KiB、標準3公理。object 7d4e4161ada8a6418b1212defab7d3aca1f40191d6a29bc7b4bd5b6ca91b2155。
RectangularH3.FiveM11Plan1302.grid_5_22_27_1302 : GridSpan 5 22 27 58。4局所385物理行＋Plan。object 3757905614bcda48247af9d6cf27ac64c93449b29f9380bfe5686d618a90c5d1。両方Valid実受理。
RectangularH3.Backwards107.grid_five_gap5_five_family1302 {m : ℕ} (hm : (((m=10 ∨ m=12) ∨ m=15) ∨ m=13) ∨ m=11) : GridSpan 5 (2*m) (2*m+5) (5*m+3)。
RectangularH3.Backwards107.valid_five_gap5_five1302 : Valid fiveGap5FiveHit1302。
RectangularH3.Backwards107.small_deficit_leaf_without_five_five_iff1302 (Q : Scope) :
  (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b → GridSpan a b c (expected a b c)) ↔
  (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b → ¬fiveGap5FiveHit1302 a b c → GridSpan a b c (expected a b c))。
M10/12/15だけでなくM13/11を実消費。3点・4点中間を未起動撤回して、5点直接にまとめる。object b5e17ec6e8f1de3ff31454e7a2f2429683c7ca127a895c1b1cb56a9676662957、strict2.370s/2798372KiB、audit1.962s/2774628、K6.153s/2469564。公式cutなし・全smallDeficit未証明。

D: RectangularH3.WidthStep.grid_six_short_even1302 {b : ℕ} (hb : 6≤b) (he : b%2=0) : GridSpan 6 b (b+2) (expected 6 b (b+2))。
元Pencil基点(6,6,8)、真rank3b−2と幅stepを消費。strict3.120s/2671060KiB、audit1.84s、K3.31s/2316360KiB。個別幅列挙なし、early全称ではない。

B: RectangularH3.Backwards107.grid_rank_top_whole_divisor1302 は元MidSpareCritical.grid_sliceから真topの全整除を実供給。direct_first_rank_box_half_divisor1302 によりhD未供給を (a∣2*r∨b∣2*r) ∧ ¬a∣r ∧ ¬b∣r に縮約。完全な全称型は Verified/Central/BoxAWholeDivisor1302.lean。A source Dタグ11024中、外部算術の全割7461・半割3563はP50 live数でも公式cut数でもない。

## V24最短経路（EとF共通）
RectangularH3.Four.V24.generic_pencil_real_pair_frame_roster1302 {b k : ℕ} (h : k<b) :
  Contact.Generic (fun z : PCoords1302 b k→ℂ =>
      ∃ y : PencilRoster1302 b k→Fin b→ℂ,
        Function.Injective pencilSlope1302 ∧ Function.Surjective (rawP1302 z).mulVec ∧
        Function.Injective (pairMatrix1302 pencilSlope1302 y).mulVec ∧
        LinearMap.range (pairMatrix1302 pencilSlope1302 y).mulVecLin= LinearMap.ker (rawP1302 z).mulVecLin)。
実P0、Vandermondeと余軸2×2、det pivot1、Cramer補正、同一raw共通非零積を全部供給。V24 §6.11 実商汎用入口完成。object be47628accb94ca472d05590cd8f2a43f36a36158cd0a80945cc55e2dcb769bf、厳格・監査・独立合格。hOpenGenericと同じ座標上でGeneric.and/nonemptyを実消費できる。a4全域や半割全域のGridSpanまでは未供給。
F: V24 §6.157の実共通Y/核、任意元i、原区間/markの割当と全先行partner rankを EvenDivisorMarkedMoment1302/FirstPartner/MarkedKernel/FirstPartnerBundle1302 で実供給。
§6.159の実P_s補間を任意相異なる元t_iで実装。初期の根unity特殊化は§6.12のM(T)の指定根と同時とは限らないため、その特殊化だけでは原接続に使わない。EvenDivisorPaperBasis1302: 元H=∏(T−t_i)、P_s基底、P_m(t_i)=0、三角係数行列とVandermondeからP_s評価surjective。EvenDivisorPaperMoment1302: 係数抽出と完成差商を任意の元t_iで証明、元論文§6.15のh≥1にも対応。EvenDivisorPaperIntervalFrame1302: 元区間/印rosterが与えられた場合に同じY/t/wで先行・部分受信先の読み戻し。EvenDivisorPaperPartner1302: 同じ元Yで全先行商rankと残余核を供給。すべてstrict/audit/K合格、証跡はMETRICS/封印。
EvenDivisorPowerVelocity1302: 元Eq.(24)の任意冪の物理速度、対角完成差商（通常行を実消費）を元接行列conormalから得る。厳格2.552s/2585032KiB・監査・K受理。EvenDivisorRemainingPartner1302: 旧先行印の係数ゼロの同じker Yで未使用β印＋通常2条件の独立性（§6.158 l≥mの点毎のrank）を実証。strict2.529s/2590040KiB・監査1.789s/2555528・K受理。
Eの§6.11とこれらを接続するためのrank-openの実供給、§6.159 M(T) cyclic interpolationの全区間rankと残余の実構成、§6.160最後の二条件、§6.161全相手同時非零・元変形→GridSpan が未供給。半整除全域は未閉鎖。

## 箱Aの算術健全性
元checker直接A13でメモリ失敗、pure raw A13 strict成功/K17s停止は未受理。純Initのexact twin（BoxANumeric1302）とstreaming（BoxAStream1302）の同一性、BoxANumericBridge1302 元 checkerへの等号を実受理。A13 stream全52幅 strict14.697s RSS1973700、audit0.651s、K15.729s RSS1913368、object 7d6b92874029658d0d217c66330be8ee41ee1b1e295540e4083a05690547e482。BoxAWindow1302 の exact eligible→ab/2<r<ab−3bによる不適格index省略は受理。A24 worst幅群の結果は最終追記。source95,628算術topと新幾何GridSpanを混同しない。hP/Uは旧HIGHER・Case3aの条件外（E>3b）。H,C,B,J,R,SとX.3長門の実仮定は別。
## A中央と各葉の残余
A: V24 X.2原(77)のstarless同一slot/frameの実供給を進める。全所有者Atlas→有限非零積→Out→Physical→GridSpanと長門、(75)の必要条件供給が残る。B/Cの長門は短門の強い長さ和を仮定しない。
D: 元物理δ補正と一次関係、実ω、secured B/C実読戻し、第5.6–7節元商の補償消費を進める。例外の全対応同一raw・元低/高rank・全辺割当は別。奇偶真rank-jump基点一般を未証明とする。
E: P50 a4の短第三辺を旧Spare条件から排除する four_p50_long1225、V24必要な整数budget受理。小幅c15/c17既受理を再検証せず直接消費、小幅全称の実合成は最終追記。通常/paired枝は未供給。
残り６全称入力と３有限箱の正確な条件は Audit/RESIDUAL-1302.ja.md。最終公式root消費に必要なものだけを維持する。
## 検証制約
Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。-j1 -M3350、warningAsError、strict/audit22秒、独立K17秒、単一共有lock、MemAvailable4450000KiB床、propext/Classical.choice/Quot.soundのみ。上限変更・有料CIなし。strictのみ・K未受理・数値候補と無条件領域を区別。旧root未再走。

## 13:20実出口更新
E: RectangularH3.Backwards107.four_p50_small_grid_direct1302 {b c : ℕ}
 (hs : Strict 4 b c) (hp : scopeAfterFiveM181140 4 b c) (htop : c=smallRankHigh0225 4 b (expected 4 b c)) (hb : b<10) :
 GridSpan 4 b c (expected 4 b c)。
旧受理分類とc15/c17を実消費。P43〜P50の定義16のみexact replay（同名ScopeOnly重複なし）。strict4.849s/3437164 KiB、audit2.752s/3401832、K10.512s/3089508、標準3公理。source ac1ef1fc8339df23ab4677d29e9a85e1e21f2c154bfba0dc763e3ef24e670f5b、object 07b5ef418e76da04c8f7cb10ab92b17d8373ee03ffab97389aed1df1da64cdd5。真rank-topのb<10は無条件GridSpan供給済み。独立の非空性証明なし、公式切断追加なし。a4 b≥10の全域未供給。
F: RectangularH3.EvenDivisor.paper_partial_physical1302 は原全rラベル中の source J : Fin m↪Fin r にwをzero-extendし、元Eq.(24)の冪速度物理conormalを元t上のP_s係数抽出に実消費。hy/hx, 真のhOrd/hTan, 区間後続の範囲条件を保持したまま、部分受信先の実モノミアル行の消滅を得る。任意相異なる元t、元yと同じ元mark、別raw無し。strict/audit/K合格。これは§6.159の物理読戻しの不足解消であり、M(T) rank全域・§6.160・§6.161の無条件領域GridSpanを意味しない。
B: A13実元checker定理 boxA13_hcheck1302 {b} (hb:13≤b) (hB:b≤64) : boxAWidthCheck1225 13 b (boxAStreamCode131302 b)=true 受理。A24最悪41幅のwindow健全性を含むsource検査もstrict8.505s RSS1771440、audit.458s、K9.720s RSS1693768、object874d1377f7e07d490239b048dd8e710b0989b337ee7b99046c9509f53a03a37e 受理。全幅のhcheck集約は別。
D: WidthDualConsumer1302 受理。securedの実ω、旧角腕補正と一次微分不変性、grid_step_firstorder_dual1302 は M*V=0 と実N*Vのconormal separation を消費して実GridSpan。原全対応の同一raw・全グラフ割当とrank分離は未供給。

## 13:24 箱Aの全称hcheck実受理
RectangularH3.Backwards107.boxA_full_hcheck1302 :
 ∀ a b, 13≤a → a≤24 → a≤b → b≤64 →
   boxAWidthCheck1225 a b (boxAMixedNumericCode1302 a b) = true。
558全幅のsourceコードは全てそのまま。純Init exact twin、streaming、必要rank窓の健全性で、旧checkerと一致した全量を厳格Lean/独立Kで受理。残りの算術を推測で省いていない。'BoxAMixedNumericAll1302' と 'BoxAMixedFullHCheck1302' が全称集約を実消費。strict2.558s/2786816KiB、audit2.125s/2765576KiB、独立K受理。
source95,628右端の分類源に対する健全な算術判定の網羅完了。実P50 live数、公式cut数、実GridSpan件数ではない。
元hcheckを実供給できるため direct_first_rank_box_half_divisor1302 P boxAMixedNumericCode1302 boxA_full_hcheck1302 の残引数は hHalf, hP, hU, hOther の4つ。以下が厳密な型で、top=smallRankHigh0225 a b r。
共通: ∀ a b r, 13≤a → a≤24 → a≤b → b≤64 → BoxAEligible1225 a b r → P a b top →
hHalf: (a∣2*r∨b∣2*r) → ¬a∣r → ¬b∣r → GridSpan a b top r.
hP: 4*(a*b-r-L a b)≤5*L a b → GridSpan a b top r.
hU: 2*L a b≤top+5 → GridSpan a b top r.
hOther: 4≤boxATagAt1225 (boxAMixedNumericCode1302 a b) r → boxATagAt1225 (boxAMixedNumericCode1302 a b) r≤9 → GridSpan a b top r.
箱A全域は未閉鎖。いずれも原Scope/topを保持。B/Cへ同じ健全判定器を展開するのは実幾何と全称A出口の完成後。
79fbde19360ddc301a98d3dcf1ed52281e43ee2dd6b07c7e6b5f3d7cb294316e  BoxAMixedFullHCheck1302.lean
0fb0c04233ba79f9c01805e2cc4ca2b156ec6a68a504e9d54c14d8facfa62138  BoxAMixedFullHCheck1302.olean
b8e130f4f4ec167a6a700ab3383d353de69fb52e08945a52fa23f0c6e77cf525  BoxAMixedFullHCheck1302.strict.log
53378b0e22deb7bfe8dae456aad0145f02381520c10a49a9235414165cd6ef0e  BoxAMixedFullHCheck1302.kernel.log

D第2無条件ray: RectangularH3.WidthStep.grid_five_short_odd1302 {b : ℕ} (hb : 5≤b) (ho : b%2=1) : GridSpan 5 b (b+1) (expected 5 b (b+1))。
元既受理基点(5,5,6;11)とrank expected_five_short_odd1302 (n:ℕ) : expected 5 (5+2*n) (6+2*n)=11+5*n、margin=3の実幅帰納。strict2.684s/2657832KiB、audit1.937s/2617608、K3.427s/2313360、標準3公理。source2f8f27fd060fdd5edd16556fb801b581dba34c2b25c1b06b6060d8060b33c5e8 object e575007ff1bb5754cc7989c8b00e12b2e88581a03e314c831cb1832e371b679d。新cutなし、early全域は未。

## 13:25以降の最終直接消費
A: x2_actual_starless_i_collision_short_full_exit_allg1225 (module X2ActualStarlessICollisionShortFullExitAllG1225) の実短門S4 FullExitまで厳格・監査・K受理。S3星無しj/両無しの原record・予算は受理だが全slot消費未完。全受信先Atlas→Out→Physical→GridSpanと長門は別。各正確型は担当Aの ACCEPTED-TYPES-1302.txt / NEXT、receiptは封印。旧marked allgを再検証しない。
F: RectangularH3.EvenDivisor.paper_roster_of_marks1302 により、指定済み分離された印の元指数から保持行の実埋込、初期定数行0、各印の直前行、印との非交差を供給。§6.159の正しい幅予算から印そのものを選ぶことは残る。元PaperBasis/Partnerと任意元t_i・同一核に接続。
C: M16の大630行型のDataと既dispatch Rows06 (390–454) 65/900実物理行が厳格/独立受理、全Witnessは0/4。M16未起動20票・一般未起動5票・M21未起動29票は退避。M21 0/910 Lean行、外部1810/1810厳密計算済も幾何Lean受理ではない。残りM16純250–310秒概算はM11の実shard時間に基づく開始時概算であり、その後の2受理分を除く。一般数学的入力の総工数は確定不能。
F: even_divisor_residual_budget1302 受理。s≥2,k≥3,ell≤(s−1)m,k ell≤m(D+2(s−1)) の下、w0=min(s−1,D/(k−2)), f=w0(k−2)≤D、ell≤w0*m 又は w0<s−1, 2≤D−f+2≤k, k*(ell−w0*m)≤m*(D−f+2)+2*((s−w0−2)*m)。Eq.(23)から必要な§6.160予算を正確に消費。exact object58dcaaf6608d83e0d7a66a650d526a20da165cf97b88decaa5511b866d6455ee。
F: exists_two_conditions_independent1302 {V} [AddCommGroup V] [Module ℂ V] (F G : V→ₗ[ℂ](Fin 2→ℂ)) (hF : Function.Surjective F) (hp : ∀ c : ℂ, Function.Surjective (G-c • F)) : ∃ y : V, F y 0*G y 1-F y 1*G y 0≠0。V24 §6.160の二次元値空間の同時独立条件を原比例証明で実装し合格。object e3b4599ffaa5cec922764b2b2bbb306dfe3d7aa35fa8a1a26c69d42cf4d93ed2。実Pのpencil全射条件、共通直線退化の逐次消去と全元rawは未供給。
F: remaining_marks1302 {D q s : ℕ} (α : Fin q × Fin s ↪ Fin D) : ∃ β : Fin (D-q*s) ↪ Fin D, (∀ g j h, α (g,j)≠β h) ∧ (∀ x : Fin D, (¬∃ p, α p=x) ↔ ∃ h, β h=x)。未使用印が全て残余βに一致する実供給受理。object7c767a390e71c281bca379cad441c570c37f485db27b802ae5384bf0e200a00e。
A最終: S4 FullExit受理を含む6対。S4 Original は旧受理X2BuildMarkedCollisionI1140のimport path不足、strict0.752秒、型検査前の環境停止。数学的反例ではない。原同名異版を混在させず次回正しい旧IBuild0検索pathのみ供給する。全受信先Atlasと長門は引き続き実数学入力不足。
D最終 WidthLowSecured1302 r1受理。低実行＋securedY実列で旧B一軸少ないrow_surj_of_card1140を消費、同元ラベル。strict4.149s/2583288KiB、audit1.984s/2542676、K3.319s/2244304。例外算術r1未起動・全対応の同一raw hK/hSep未供給。
最終後着 X2MixedCollisionShiftFamilyOfAtlas1225 はstrict/audit/K受理。S5のAtlasからfamilyへの条件付き実消費であり、Atlas供給・原Out/Physical・GridSpan全域まで完成したとは数えない。
13:26 JSTの予定停止を実施。新規生成なし。今回の進捗は、箱Aの全称算術入力1を完全解消、全整除の実幾何を供給、a4小幅真top、a5の2固定点と5点直接消費、2短辺一般族、6.11と6.157〜160の原証拠の改善。13葉の全域閉鎖増分0、公式切断増分0。H3Exact全域は未完成、公式提出・PRなし。純検証の合計や件数を証明率に換算しない。最終計測・未起動/失敗分類はOperations/MEASURED-SUMMARY.txt と TICKET-STATUS-1302.json。既受理P50を再検証していない。

最終drain訂正：WidthExceptionArithmetic1302 r1 は停止直前13:25:57dispatch、13:26:08受理のため「未起動」から受理へ更新。RectangularH3.WidthStep.width_exception_inputs1302 は原幅margin不足から例外式と必要な高低本数・次数の算術入力を実供給。厳格5.374s/2653716KiB、audit1.833s/2544924、K3.974s/2252920、標準3公理。objectcc3dad2a92399f11deedb6833399b190ddca60572cf9c8f0cecc395ba187279e。D14対、全対応幾何のhK/hSepは未供給。
最終実測：89 paired受理（証明率ではない）、52未受理試行、5無効票（source/audit等、型検査と区別）、4任意未起動ticket退避。strict367.649秒、audit147.737秒、独立482.587秒、最大strict3437164KiB、K3089508KiB。初回〜最後の実wall1340.015秒、ロック保持イベント和1304.337秒・外部待ち0.722秒。未起動・退避は数学的不成立ではない。封印と全metadataの遠隔照合後に固定SHAを報告する。
