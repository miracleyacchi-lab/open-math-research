# 長方形H3 Lean化 2026-12-23 10:59開始分
基準commit 657cfd7c5b6e3df144e065f743b907ab19f895ef、tree f21783382a8b7d67545bb5f63133219f42e5cce7。研究ブランチ research/rect-h3-global-lean-plan-20261219。第4版・統合稿・V24・受理済み原本を固定。Lean4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350、warningAsError、strict/audit22s、独立K17s、単一共有lock、MemAvailable4450000KiB床、標準3公理 propext/Classical.choice/Quot.sound のみ。提出・PR・有料CIなし。

## 今回の公式増分：P44→P45→P46→P47、3切断すべて実非空
1. RectangularH3.Backwards107.grid_general_first_excess_all1059 {a b c : ℕ} (hs : Strict a b c) (he : deficit a b c=L a b+1) : GridSpan a b c (expected a b c)。
q=a−1,n=b−1,R=q*n, j=floor(q*(q+1)/(b+q))、真top=q*(b−2)+j、k=q−j>0。旧一様4追加選択の容量を、曲がったradial X^(q+1)−t_j X^q と同じ実標点のベクトル・Gale周期により n+min(n,q+1) へ拡張し、R≤k*(n+min(n,q+1)) を厳密なNat算術で供給。全許容実配置、同階数真右端輸送、有限体外部候補でない。generalFirstExcessAllHit1059 := fun a b c => deficit a b c=L a b+1。valid_general_first_excess_all1059 : Valid generalFirstExcessAllHit1059。
P45 : RectangularH3.Backwards107.official_after_first_deficit_all1059 : H3Exact ↔ Ends scopeAfterFirstDeficitAll1059、scopeAfterFirstDeficitAll1059 := afterHit scopeAfterGeneralFirstExcessShort1015 generalFirstExcessAllHit1059。
実非空：five_14_49_p44_actual1059 : Strict 5 14 49 ∧ expected 5 14 49=52 ∧ 49=smallRankHigh0225 5 14 52 ∧ scopeAfterGeneralFirstExcessShort1015 5 14 49 ∧ Cap scopeAfterGeneralFirstExcessShort1015 5 14 49。five_14_49_p44_cut_by_all1059: generalFirstExcessAllHit1059 5 14 49。旧容量 51<52、全107祖先非Hitを型付き小分割で実供給。全第一欠損の追加検証終了、旧四つのcutは祖先として保持。

2. RectangularH3.Backwards107.variable_balanced_all_grid1059 {a m p t : ℕ} (ha:7≤a)(hp:p≤1)(ht:6≤t)(hm:a*t*(2*a−4+t)+4*(a*a)≤m) : GridSpan a (2*m+p) (2*m+p+a−2+t) (expected a (2*m+p) (2*m+p+a−2+t))。
旧hSize 2w+1≤e がpacketの上界に必要だったことを分離し、各実packet長[d+1,min(e,2d+1)]、総和・連続offsetを実証明。全4剰余の生成を新compilerへ接続、同一幅予算下でt上限撤廃。balancedVariableHit1059 := fun a b c => ∃ m p t : ℕ,7≤a ∧ p≤1 ∧ 6≤t ∧ b=2*m+p ∧ c=b+a−2+t ∧ a*t*(2*a−4+t)+4*(a*a)≤m。valid_balanced_variable1059 : Valid balancedVariableHit1059。
P46 : RectangularH3.Backwards107.official_after_balanced_variable1059 : H3Exact ↔ Ends scopeAfterBalancedVariable1059。
実非空：balanced_candidate_live_p45_1059 : Strict 7 157346 157452 ∧ expected 7 157346 157452=550888 ∧ 157452=smallRankHigh0225 7 157346 (expected 7 157346 157452) ∧ scopeAfterFirstDeficitAll1059 7 157346 157452 ∧ Cap scopeAfterFirstDeficitAll1059 7 157346 157452 ∧ balancedVariableHit1059 7 157346 157452 ∧ ¬scopeAfterBalancedVariable1059 7 157346 157452。全108祖先非Hitを実消費。旧Active gateの必要式6R+a≤a(c+2b)により新t>2a−6領域は旧Active自体の外側。
P46PositiveWidth1059: 7≤a,L+6≤c,P46 a b c → b/2<a*t*(2*a−4+t)+4*a² (t=c−L)。OUTERでt≥6ならt≥9、幅上界を実Scope消費。全t全域とはしない。

3. RectangularH3.Five510Physical1059.grid_5_5_10_1059 : GridSpan 5 5 10 14。P46実liveを前もって確認し、prime=2、seed459、実接行列全250行の厳密3シャード証明、整数リフト→標数0→元GridSpanを消費。valid_five510_1059 : Valid five510Hit1059、five510Hit1059 a b c := a=5 ∧ b=5 ∧ c=10。
P47 : RectangularH3.Backwards107.official_after_five510_1059 : H3Exact ↔ Ends scopeAfterFive5101059、scopeAfterFive5101059 := afterHit scopeAfterBalancedVariable1059 five510Hit1059。
実非空：five_5_10_p46_actual1059 が Strict、expected=14、真rank-top、P46、Cap を実証明。GridSpanとliveと実切断をすべて独立受理。
NEW-OFFICIAL-ROOT.lean はP47。計110cut、今回3増分、3全て旧残存との交差実非空。最終H3Exact全域は未完成。

## 残存義務の直接消費
official_after_five510_iff_direct_rank_tops1059 : H3Exact ↔ ScopeRankTopInputs0711 scopeAfterFive5101059。
official_after_five510_iff_direct_boxes1059 : H3Exact ↔ DirectUnboundedInputs0711 (ScopeRankTopGuard0711 scopeAfterFive5101059) ∧ DirectFiniteRankBoxInputs0711 scopeAfterFive5101059。両受理。
P47RankTopScope1059 も独立受理。Strict下真topでQ ↔ 全110Hit非該当。p47_no_first_excess1059 : scopeAfterFive5101059 a b c → deficit a b c ≠ L a b+1。P45FlatOfficial1059 は初回K17秒timeout後、strict/audit/source/olean不変・実到達hardlinkでK1.504s受理。P46Flat/P47FlatLeanの最終全面flat公式合成はnative interpreter OOM、個別受理の2事実を合成済みとは宣言しない。全称6無限＋3箱は Audit/RESIDUAL-1059.ja.md。全13葉の全称閉鎖新增0。

## F：正式moduleで中央の実証明を閉じる
旧native P42+MixedValid union7141 main/追加337/229478664 bytes、strict interpreter OOMを再走しない。Lean正式moduleを使い、元の型・level・定義本体・証明項の実依存を抽出、Lean.addDeclで通常kernel再登録、inductive/ctor/recursorのメタデータ照合。既存axiomの新設、proof省略、ヘッダ偽造はしない。
Arithmetic 48 units、Scope 247 units、旧first-excess-short Valid 132 units の小型pilotと実Ends消費受理。次に旧mixedの実証明1254 units（1295宣言、11inductive、1876外部名、312実source object 217349424 bytes）を9群に分割して全受理。重複7宣言は元type/level（defなら値・安全性）を照合。決して別Scope異版を混入しない。二つのstandard Mathlib object不足は元SHA一致補完・全native Mathlib overlayで復旧。group05で別module由来private同正規化名の衝突が生じたので3境界へ分割、名変更/証明変換をしない。group03のaux audit lint失敗は公開監査定理を選び直し、型/数学と区別。
9群のpublic .olean 合計15938120 bytes、private proof .olean.private 114311016、server 8088。全private証拠とir等も封印。元312 objectsのraw比較はRSS削減保証ではない。
RectangularH3.Backwards107.modular_mixed_cut1059 (P : Scope) : Ends P ↔ Ends (afterHit P mixedShortHit0853)。
RectangularH3.Backwards107.modular_official_mixed1059 : H3Exact ↔ Ends (afterHit (afterHit full generalFirstExcessShortHit1015) mixedShortHit0853)。
両方実受理、後者strict1.413s/1544696KiB、audit1.689s/2743644、K2.072s/2435988。実consumerまで到達。P47全110cutとの合成ではない。旧P47 legacy rootと同名新moduleを混在させない。P46のproof実到達54356宣言/2789 providers/外部4192、Scope231宣言/158 providers、143未参照providerは一括削除不可。次は実Validごとに群を最小化し同じmodule境界へ累積root移植、または大きいD8/BAND等を短い数学証人に置換。53k全量の反射再検証を自動的に開始しない。Archive: Audit/ModulePlan/MODULE-PLAN-1059.parts.sha256。

## A/B/C/D/Eの補足
A: j衝突（2k+2=a）のmarked i,j/g noneに対して、同一rawのNext/Out/実H0/例外augmentation、元整数ledgerからGeneric全spanまで x2_actual_marked_collision_j_short_full_original_generic1059 受理。i衝突とnext衝突の必要局所射影・N回避、厳密label配置を受理。他mark組合せ・全gの同時非零積と全Hall・長門実出口は未供給、全域GridSpanなし。真live衝突/長門未確認のため大規模列挙停止。
B: valid_mixed_break_top1059、valid_mixed_canonical_break_top1059、grid_13_22_55_mixed1059 : GridSpan 13 22 55 179。旧Grouped否定が未完で真Scope未確定。混合七行の新条件は mixed_break_top_implies_native1059 と mixed_native_true_top_iff1059 により真topで旧mixedに包含。別cut不要。旧mixedのP47実消費だけが統合残。
C: 第一欠損全域終了。a5第一欠損の旧Grouped一般否定や第二帯の正確な商余り式を実証、前者は旧構成の不成立でGridSpan否定ではない。8偶幅gap5候補の全Scopeは未確定。510の実有限証人を再走しない。
D: t有界条件を撤廃したP46全4剰余、真live確定。a=7早期幅 b≤147 の元祖先消費、c=Lのseamでa,b奇数等の算術縮約（p44_seam_remaining1059）。c<Lの一般角帯商は未証明。
E: a4真残存s≥3の旧一様Gale容量不能 (R−c)*(E/s)<R をs≥3,2s≤Lで実Scopeから証明。複数行の共通Γ実構成、7native radial、cross5/2行・cross2/1行、同一raw非零積から grid_four_b9_c15_multirow1059 : GridSpan 4 9 15 21 をstrict/K受理。真P47 Scope非空証明は未完、今回公式cut増分0。c17は8native cross4＋9印2行/13印3行periodの設計・外部診断のみ、Leanの幾何出口未完成。BAND91既受理物を再計算しない。

## 再開
正準P47の公式型と実閉包manifestは OfficialReplay/Five510、実物理証人と全ログは Seals のBATCH.json＋パーツ検証表、各担当状況は Audit/LANE-*-1059.ja.md。厳格と独立を区別し、未受理ソース・失敗・未起動は Operations/RESUME、TICKET-STATUS、EVENTS を参照。既合格成果を再走しない。公式提出なし。

## 終了時の補足
AのLiteralShortLeadingAvoid最終受理も含める。Eの valid_four_b9_c15_multirow1059 : Valid fourB9C15MultirowHit1059（a=4∧b=9∧c=15）も全検証合格。Dの p46_seven_seam_no_scope1059 {b c}(hs:Strict 7 b c)(hc:c=L 7 b) : ¬scopeAfterBalancedVariable1059 7 b c、p46_outer_rounding_residual1059 と p46_outer_ninth_residual1059 も受理。後者 t=9 で42≤a、δ=1、a+b+c−2≤a*9*(2*a+5)。c<Lの一般幾何は未完。

## 正準根の原検証証跡（native/fresh）
P45: FirstDeficitAllCutP441059。source/object SHA256: 50dd3dd856c25ef350b32ac33bd7bd35fe0fe7bbd69c434a5a89aec9129706ce / 28eaacb2e162c5cfc5ea1e2140b4fcfc0e70a85b8d4e1383fef67da4bb73d871。native wall=4.491 peakKiB=3421404 exit=0; wall=2.489 peakKiB=3389536 exit=0; wall=4.765 peakKiB=3075360 exit=0、fresh wall=2.551 peakKiB=3442336 exit=0; wall=2.424 peakKiB=3409396 exit=0; wall=2.794 peakKiB=3093408 exit=0。同一 object。6820 main、11715 companion、frontier0。
P46: BalancedCutP451059。source/object SHA256: 98fcf4a259cc060cccc9fd2d5c59c8035e00a5b38bf9507552fa2fb532101887 / 03ddd5d31e61c8931a8b99065ad50d11ee1b14c873a13b507065ee68d42e3205。native wall=2.977 peakKiB=3449176 exit=0; wall=3.017 peakKiB=3416220 exit=0; wall=5.389 peakKiB=3100944 exit=0、fresh wall=2.302 peakKiB=3449284 exit=0; wall=2.295 peakKiB=3414924 exit=0; wall=2.678 peakKiB=3099968 exit=0。同一 object。6837 main、11715 companion、frontier0。
P47: Five510CutP461059。source/object SHA256: c65e1a3cdadfb424fa0518f4c1b34c380de1683016e5ebba633c7f8f9fa74f01 / 411847f01263bc2a997c878446debae5198834c017baf6ff573e3bd71ac1ad8a。native wall=3.343 peakKiB=3447300 exit=0; wall=2.864 peakKiB=3416584 exit=0; wall=6.844 peakKiB=3104964 exit=0、fresh wall=2.599 peakKiB=3450192 exit=0; wall=2.178 peakKiB=3415988 exit=0; wall=2.951 peakKiB=3101152 exit=0。同一 object。6844 main、11715 companion、frontier0。

## 純実測集計
Distinct sealed paired module receipts 123 (includes diagnostic and exact replay, not proof percentage)
strict: sum 434.714s; peak 3450148 KiB
audit: sum 238.429s; peak 3418344 KiB
kernel: sum 485.429s; peak 3104964 KiB
dispatcher results {'invalid-ticket': 3, 'accepted': 124, 'not-accepted': 69}
hold event sum 1461.451s, external wait event sum 26.807s (not wall clock)
first to last dispatched/result wall 1558.792s
new optional pending tickets withdrawn 0

全1950ファイルの原sha256/size/pathをRESUME内REASSEMBLY-SHA256.tsvに保存。1100個は他封印またはexact closure archiveの同一SHAメンバを参照、850個は今回のresume archiveに保存。原件削除ではない。元重複archiveはローカル保持。
Accepted124 dispatcher（3回fresh重複を除き、元strict/audit不変のK-only2を足すと123 distinct）。全て新規数学定理数や証明率ではない。69 not-accepted は型、lint、資源、探索経路の違いを分け、未起動はticket別。
