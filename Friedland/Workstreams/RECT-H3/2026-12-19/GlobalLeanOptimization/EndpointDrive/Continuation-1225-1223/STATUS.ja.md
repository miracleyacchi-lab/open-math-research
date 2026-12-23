# 長方形H3 2026-12-23 12:25開始分
基準commit 2a962d6ef1521d6d5e85829cbc85adb0305fac67、tree 10ed0cbd2e5e2fd61305bb767227a2bce3f90248。第4版・統合稿・V24および既受理原本固定。
正式根（変更なし）：
RectangularH3.Backwards107.official_after_fiveM18_1140 : H3Exact ↔ Ends scopeAfterFiveM181140。
root source eca4ad903998b8defe179a3e533cbb3e2eb696a119eb36e4ffc25785f2176bc1、native/fresh object 6fb85dc897c87b93314993f38795783a0b9392ca656f94327aef2c5ca1b38ef4。6875 main/11715 companion/frontier0。累積113切断。
既受理のP50 root/first/second deficit/M18/c15/510/P48幾何を再走しない。今回は新規個別cutを作るための作業ではなく全称葉を減らす経路を実施する。公式H3Exact全域は未完。公式提出/PRなし。

## F: 正式最終入力を、BAND91 と mixed を除いた精確な残存入力へ縮小
V24 actual W.1 p763, §9.4 lemma9.1 p499, §9.8 theorem9.4 p504 等。P50 direct boxes同値の実Lean型と原論文を照合。正確な論文対応表 Audit/PAPER-CONSUMER-F.tsv、経路比較 Audit/ROUTE-COST-1225.ja.md。
SmallDeficitBandConsumer1225:
RectangularH3.Backwards107.small_deficit_leaf_without_band_iff1225 (Q : Scope) :
 (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b → GridSpan a b c (expected a b c)) ↔
 (∀ {a b c}, Strict a b c → Q a b c → deficit a b c≤3*b → ¬band91Hit0013 a b c → GridSpan a b c (expected a b c)).
direct_unbounded_small_deficit_band_discharge1225 は6入力中smallDeficitを実BAND91の既受理GridSpanで消費。
strict6.400s/RSS2887228KiB audit4.080s/2867640 K11.233s/2558024、object2549d1b0d2de2d1906c4319b1f810d6a6eccc4ae6ab0793ad00aeed1887affad。
正式module差分残8396の一律再登録は不要にする方針。元BAND91完全物理証明42窓4終端とValidityを再検証せずnative直接消費。
DirectBandMixedInputs1225:
direct_boxes_band_mixed_residual_iff1225 (P : Scope) :
 (DirectUnboundedInputs0711 (ScopeRankTopGuard0711 P) ∧ DirectFiniteRankBoxInputs0711 P) ↔
 (DirectUnboundedBandResidual1225 (ScopeRankTopGuard0711 P) ∧ DirectFiniteMixedResidual1140 P).
strict4.900s/3015680 audit4.923s/2980720、長い172検索経路のK初回17.018秒停止。strict/audit済の原source/oleanを保ち、既照合provider hardlink (4288ファイル、歴史manifestとの差0)の12検索経路によるK-only独立再生2.700s/2675072合格。object e7b55a8051bdb36f1386f382eea55603c2584fd4c7599643b90f5b89d515deb8。最初のMathlib欠落・K timeout・PATH誤りを別保存。

P50NativeBandMixedLeaf1225:
RectangularH3.Backwards107.p50_direct_boxes_band_mixed_residual_iff1225 :
 (DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFiveM181140) ∧ DirectFiniteRankBoxInputs0711 scopeAfterFiveM181140) ↔
 (DirectUnboundedBandResidual1225 (ScopeRankTopGuard0711 scopeAfterFiveM181140) ∧ DirectFiniteMixedResidual1140 scopeAfterFiveM181140).
元P50のScopeの原230+1宣言を、同じnative葉環境に原型・値・型・名前・安全性照合して登録（既存同名は型/level/value/kind一致のみ再利用、別ScopeOnly oleanの混在なし）。旧P50公式根の証明全体はimportしない。strict5.215s/3072396KiB、audit1.847s/2985984、K3.081s/2675304、標準3公理。source7e4f388fbad925b3b489d378b476ba4cd401f723d9e6168eb2b491be7c55dfca、object12aa46292848e8eb6f5d8320cbd9a0efb67cd9e2d1c2d9f4fc102a2cb92d0b70。
P50の実残存入力の同値が成立し、BAND91・mixedをそれぞれ該当葉の不足から除外する。これは実P50 rootと同じkernel内でH3Exactを実消費した新公式同値ではない。公式cut増分に数えない。mixedとBAND91の新非空性検証も行わない。
旧Light8 70単位再分割は22秒停止、追加の次Validのみ小分割待機。全99正式module移植（元P50 Valid追加含む）の自動実行を停止し、現行native direct leaf routeを採用。未供給99を91に減らしたとは数えない。
P50 no first/secondの旧祖先投影再試験は既受理成果で十分なので未起動撤退。

## 各担当・原資料（最終追記予定）
A: V24 X.2実原(74)(75)(78), X1; §8.28等。marked i,j/任意g の3衝突原slot/H0→同一raw→全例外→全Hall→元台帳全spanの実連鎖を受理。starless、全mark合成、長門は残る。全称箱を閉じたと数えない。
B: AのV24 §7.32(2), S.1–S.5+6.86/7.18/7.27/7.38等。Aの95,628全算術右端タグの外部照合は算術のみ、幾何と区別。X.3 strongの(75)から旧mixed短門長さ p_i+e_i+q_j+e_j≤ℓ は一般には出ない。長門は本質的に別入力。AタグcheckerとX3短門consumerの実受理を最終記録。
C: a5 gap5の既受理M18保持、M10/12/13/15二軸共通マスクの必要局所rank検証。既受理二軸直和の実消費と全称部分consumerを目標。M11/16/21未供給、gap≥6および任意a全称未閉鎖。
D: 原V24 §5.1–5.9, §6.149–153 theorem6.81。WidthGlueExit、RowPhysical/OldEdgeRead 等実消費。最小幅商の実全射と余裕条件の全称接続を最終確認。
E: 原V24 §6.7–24。a4 c17の8native crossおよびvariable periodの同一raw実consumer、紙面一般構成との最短経路。全a4は未閉鎖。

## 運用
Lean4.33.1/Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit22s、K17s、単一共有lock、MemAvailable4450000KiB床、許容propext/Classical.choice/Quot.sound。新公理・sorry/unsafe回避なし。新規公式cutを目的化しない。13全称葉の全域閉鎖数は終端結果により更新。既受理原本変更なし。

## 主要受理成果（12:45）
D: V24 §5.4 実幅帰納の不足 **同一原rawの真商全射** と元接への消費を解消。
RectangularH3.WidthStep.width_step_margin1140 {a b c r : ℕ}
 (ha : 4≤a) (hbc : b≤c) (hc : c≤b+a-2)
 (hmargin : b+c-2*(2*r/a)≤a-2) (old : GridSpan a b c r) :
 GridSpan a (b+2) (c+2) (r+a).
WidthBalancedEdges1140 の exact object 678809d66e748c1cd354820c828c596be55aac94073c553f4a9b1ab9ba0e60df。strict3.555s/2655044KiB/audit2.265s/K受理。元台帳でf(e)=2e mod a, g(e)=(2e+1) mod a、card≥floor(2r/a)を実供給。
width_stable_increment1225 {a b d} (4≤a)(a≤b)(d≤a−2)(a*((a−2)^2−d²)<a+b+(b+d)−2) : expected a (b+2) (b+d+2)=expected a b (b+d)+a。
width_even_of_bounded_bases1225 {a d : ℕ} (ha : 4≤a) (hd : d≤a-2) (hParity : (a+d)%2=0)
 (base : ∀ b, a≤b → (b<a+2 ∨ a*((a-2)^2-d^2)≥a+(b-2)+(b-2+d)-2) →
  GridSpan a b (b+d) (expected a b (b+d))) :
 ∀ b, a≤b → GridSpan a b (b+d) (expected a b (b+d)).
旧全幅S仮定を真rank-jumpまたは明示有限幅のbaseに縮める。WidthEvenRay1225 exact object7ffaf37528a33122f29fa3543d904bd259509773961e05c9293cc94e8c5d6394, strict4.367s/2686944KiB、両検証受理。有限baseの原幾何と例外§5.5–7（奇側）は未供給。

A: RectangularH3.X2.x2_actual_marked_collision_short_full_original_allg_generic1225。3衝突j/i/next、i,j標識付き、g任意印、共通元台帳から原rawの全span・全残余列・Genericまで厳格・監査・K受理。exact object68aa08260a66ebd013335f01d30667cc2309b4f0b53c8d32dd4fec48b2b41766、strict5.517s/audit2.714s/K6.042s。星無しi/j、全receiver Atlas、実GridSpan、長門は未供給。Aの同一raw/全g marked に関する最小仮定を実解消した。

B: RectangularH3.Backwards107.direct_first_rank_box_of_tags1225 (P : Scope) (code : ℕ→ℕ→ℕ)
 (hcheck : ∀ a b, 13≤a → a≤24 → a≤b → b≤64 → boxAWidthCheck1225 a b (code a b)=true)
 (hD : ... a∣2*r∨b∣2*r ... → GridSpan ...)
 (hP : ... 4*(a*b-r-L a b)≤5*L a b ... → GridSpan ...)
 (hU : ... 2*L a b≤smallRankHigh0225 a b r+5 ... → GridSpan ...)
 (hOther : ... 4≤boxATagAt1225(code a b)r ≤9 ... → GridSpan ...) : DirectFirstRankBoxInputs1225 P。
省略部の正確な全引数は Verified/Central/BoxATags1225.lean。exact object28e3dd92ec2a2458b3d82838bdb93dc2acaccc0798727eb39850c843cd9d37cc、strict2.509/2785576 audit1.956/2758140 K3.051/2449244。タグD/P/U 72,619、H/C/B 22,914、J/R/S95の95,628算術右端の外部照合は網羅の外部候補であってLean幾何成功件数ではない。実hCheckと4幾何入力未供給。X.3は(75)と短門長さを同一視せず、短門交差だけが既受理native mixedの対象。

F: A-D原6.86 pp189–198 の最小幾何不足に対し、原6.156 Eq.(24)そのものの原全mark label上の列関係を実装。
RectangularH3.even_divisor_literal_first_coefficient1225 は hY:∀ v,∑j w j*y j v=0, hi/hx 局所直線 e1+t_j e2, 異なる傾き条件htの下、literal tangentMatrix(x+lam*p)y z の原A/B/C列の明示依存係数による作用が
lam * ((∑ j, evenDivisorDifferenceWeight1225 t w i j * (p j u-p i u)*y j v)*z i k)
に厳密一致することを証明済。通常の2条件と元の第三因子・同じ原ラベルを保持。strict2.836s/2590888, audit2.203s/2546920, K4.747s/2252808。原証明の6.157–160 quotient rank/§6.161同時開と最終hDは未供給。6.36の全整除旧受理は再証明しない。

C: M10 5 20 25 53 の無条件GridSpanを実受理、Validも受理（exact grid object8e7f48850a7acff1d16b0d9b159f800043b2b536f69dfdb7d84e68d8d4211635, Valid object61f958b849b7db0af9f90a2510c11665be9bd5bdb139fba22e5d377445befd32）。4局所型800行、旧2500行の直接計算を省略。双軸maskの4所属fiberのcard一致による実輸送（DualMaskedRoleTransport1225）を直接消費。公式cutは追加しない。他M12/13/15の最終受理は終端結果のみ追記。

E: 原a4 c17の8外国線2行消去、8-native/4型の実masked witness、22元ラベルschedule、全owner共通raw、変周期global consumerを受理。最終5+17=22 Gale→GridSpanは終端結果のみ数える。
C後着受理：RectangularH3.FiveM12Plan1225.grid_5_24_29_1225 : GridSpan 5 24 29 63、object33b5a2085636e46eb8c7292c6cd72d35d85a5af6db920cf6f1b4099cfeb025b9。320実局所行のみ、通常3480行を再検証せず。valid_fiveM12_1225 も受理 object2784889122676bdc5ff85368e2ea4e74ad460134c15fad24cf9f5229230cbfa8。M10とM12の二つの実証人をsmallDeficitの直接部分族へ供給。最終consumerの受理状況を末尾更新。
E後着受理：RectangularH3.Four.Multirow.grid_four_b9_c17_multirow1225 : GridSpan 4 9 17 22、strict2.819s/2597900KiB/audit2.695s/2572112/K合格。全22元ラベル、8-native cross、異なる周期9,9,4とΓ 2,2,1、同じ元raw witness、variable_period consumerを直接消費。Validも受理。公式root切断を新設せずa4全称の該当条件の実証人として保存。

## 終端の直接実消費
D 無条件一般族：RectangularH3.WidthStep.grid_odd_seam_width1225 {a b : ℕ}
 (ha : 9≤a) (hab : a≤b) (hao : a%2=1) (hbo : b%2=1) :
 GridSpan a b (L a b) (expected a b (L a b))。
既受理PencilWideGateのa=b基点に対して実条件を証明、width_even_stable_ray1225 をK=0で消費。全奇数幅の無条件領域Strict3.765s/2678004KiB audit1.955s/2621868 K3.766s/2317740、object2b7f361ac4ff020ec594c26eb2ba3aa44cdecd9fa2f882e6f4e911d6d681f6d5。a7の再走なし、全earlyは未。
C: RectangularH3.Backwards107.grid_five_gap5_partial_family1225 {m:ℕ} (hm:m=10∨m=12) : GridSpan 5 (2*m) (2*m+5) (5*m+3)、
valid_five_gap5_partial1225 : Valid fiveGap5PartialHit1225、
small_deficit_leaf_without_five_partial_iff1225 (Q:Scope) :
 (∀{a b c}, Strict a b c→Q a b c→deficit a b c≤3*b→GridSpan a b c (expected a b c)) ↔
 (∀{a b c}, Strict a b c→Q a b c→deficit a b c≤3*b→¬fiveGap5PartialHit1225 a b c→GridSpan a b c (expected a b c)).
actual two Valid consumed; strict2.177s/2795084 audit2.353s/2771324 K6.015s/2467416、exact object18369207528e70f9ad327b6761c33a8825e0ee8571507ae11f11661be2f4dce0。公式cut追加なし。
F: even_divisor_quadratic_weight1225 と even_divisor_quadratic_conormal1225 も受理。V24 §6.157の速度t_j² eによる元(24)の対角補正項 2 t_i w_i y_i を通常列 annihilation で取り除き、同じ原conormal評価で P1 Y diag(t)w の実式を供給。6.157–160の同一原配置における全商階数と6.161が残る。BのA-D全称入力hDの完成ではない。

## 最終後着（12:49:30前後）
M15は12:49直前に全2物理Witness（275+50=325局所行）とPlan受理済みだったため、既投入Grid/Validの2件のみ単一dispatcherを最大40秒延長して最終実消費。RectangularH3.FiveM15Plan1225.grid_5_30_35_1225 : GridSpan 5 30 35 78 と RectangularH3.Backwards107.valid_fiveM15_1225 : Valid fiveM15Hit1225 はstrict/audit/独立K実受理。2点family consumerはM10/M12だけを消費する受理済み定理として固定し、その型を3点に変えない。M15は次回この実証人を追加供給する。3点の直接11,230行に対し局所1,445行、9,785直接行の検証を不要化（型/共通幾何輸送の費用は別）。M13の3新物理型受理、旧175行のゼロ標点追加輸送とPlan/Grid/Validが未供給。M11/16/21は整数配分候補のみ、実rank未検査。a5全域・smallDeficit全域は未閉鎖。
BはBoxATags1225のみ受理。X3ForbiddenOffset r0型失敗、r1未起動。X3PrefixCosts r0 linter strict失敗、修正版未投入、Native未起動。全558幅Lean網羅・各tagの幾何入力は未完。紙面X.3長門は旧mixedに流用しない。
新規無条件固定形式GridSpan 4（a5 M10/M12/M15,a4 c17）、無条件一般族1（奇数seam）、全称の帰納的幅step/有界base定理と原同一rawのmarked allg三衝突Generic、A-D original (24)とquadratic velocityを受理。新規全称13葉の全域閉鎖0、公式cut増分0、P50正準rootを維持。元P50直接残存入力のBAND91/mixed同値とa5二点部分族消費が真に検証済み。これらの全領域H3Exact最終合成は未完。旧module99 Validを全量移植する方式とBAND8396再登録は中止。Light8追加8の未消費を91に減らしたと数えない。

M15の実SHAと検証：
f06d0737c8c33ede47e67408ea08ef6f6648c01e33b46d0276d1ae0cbb55bdb2  FiveM15Grid1225.lean
c38370e74ce34f66b6f53212567ef2fc2188e28c7fa4b84934667e8ea0007b12  FiveM15Grid1225.olean
18a28d25ecc814e8b758bd2a557d588a28295bfd00be487f08f44aceb7c6fb65  FiveM15Grid1225.strict.log
ce34fcdd094dc805e7c560b0d4d2e0f2306d841c2ffb123bde72689facb971c1  FiveM15Grid1225.kernel.log
4117e345634aa5ad4e715021aad7d9402864894e41c0a00f565b4b188c2a931a  FiveM15Valid1225.lean
0ff3b8c5fcb6203ce945991a3e3fcac375f2c6b30e72d8c2c2ca395b88d1edb3  FiveM15Valid1225.olean
996e5fd96ddcc19cb2ea640681308d9c54a14a7bf5336438861fc72ac03c39cb  FiveM15Valid1225.strict.log
4cc28e75fd332527b6cca3d36d9a1fedbbb1bf286f908660c6f5c3107c8b0b23  FiveM15Valid1225.kernel.log
'RectangularH3.FiveM15Plan1225.grid_5_30_35_1225' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=2.165 peakKiB=2571456 exit=0
'RectangularH3.FiveM15Plan1225.grid_5_30_35_1225' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.984 peakKiB=2552208 exit=0
replaying FiveM15Grid1225
wall=5.491 peakKiB=2257764 exit=0
'RectangularH3.Backwards107.valid_fiveM15_1225' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.960 peakKiB=2790232 exit=0
'RectangularH3.Backwards107.valid_fiveM15_1225' depends on axioms: [propext, Classical.choice, Quot.sound]
wall=1.868 peakKiB=2768732 exit=0
replaying FiveM15Valid1225
wall=5.666 peakKiB=2463412 exit=0
最終計測：Distinct sealed paired module receipts 83 (includes diagnostic and exact replay, not proof percentage)
strict: sum 349.807s; peak 3109016 KiB
audit: sum 173.702s; peak 2985984 KiB
kernel: sum 499.431s; peak 2783012 KiB
dispatcher results {'accepted': 83, 'not-accepted': 48}
hold event sum 1294.799s, external wait event sum 18.016s (not wall clock)
first to last dispatched/result wall 1339.852s
new optional pending tickets withdrawn 0
pre-final explicitly withdrawn before M15 terminal-only extension 15 tickets

