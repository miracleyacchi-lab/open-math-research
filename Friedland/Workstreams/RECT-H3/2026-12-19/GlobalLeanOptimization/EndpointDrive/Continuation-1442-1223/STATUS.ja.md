# 長方形H3 2026-12-23 14:42 JST 継続分

基準commit `009baf9d6a5df447d44bf6c7ba326a465811bd16`、tree `c07100769184434bd9c05d55dad1ed0cf18ef08c`。研究ブランチのみ。第4版・統合稿・V24および既受理証拠は変更しない。Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350 warningAsError、strict/audit22秒 K17秒、共有lockとMemAvailable 4450000KiB床、標準3公理を維持。

## 公式根・完成状況
`RectangularH3.Backwards107.official_after_fiveM18_1140 : H3Exact ↔ Ends scopeAfterFiveM181140`
`P50 := scopeAfterFiveM181140`。root source eca4ad903998b8defe179a3e533cbb3e2eb696a119eb36e4ffc25785f2176bc1、object 6fb85dc897c87b93314993f38795783a0b9392ca656f94327aef2c5ca1b38ef4 SHA照合一致。累積113cut固定、今回公式cut増分0。新たなsingleton切断、非空性検査、公式root再走はしない。
全域H3Exact、公式最終命題、13葉全域は未完成。提出・PRなし。
既存最終残存型：`DirectUnboundedBandResidual1225 (ScopeRankTopGuard0711 P50) ∧ DirectFiniteMixedResidual1140 P50`。各直接葉の新受理済み縮約は下記。真top・祖先Cap・元Scopeを保持する。同一環境で最終6+3証人を消費する合成は未完。

## 新たな無条件領域と実消費
- M21：残5行群各55行を含む910/910、実2/2 Witness合格。`RectangularH3.FiveM21Plan1302.grid_5_42_47_1302 : GridSpan 5 42 47 108`、`valid_fiveM21_1302`、`grid_five_gap5_seven_family1338 {m:ℕ} (hm : (((((m=10 ∨ m=12) ∨ m=15) ∨ m=13) ∨ m=11) ∨ m=16) ∨ m=21) : GridSpan 5 (2*m) (2*m+5) (5*m+3)`。直接小欠損葉 `small_deficit_leaf_without_five_seven_iff1338 Q` の相互同値まで受理。六点は既受理、今回の新点はM21だけ。
- 中央短門：前回CommonのK停止を同一検査の三度目ではなく実宣言閉包を必要部分に分割。Common、物理Grid、`RectangularH3.Backwards107.grid_of_mixed_collision_short_hit1442 {a b c : ℕ} (h : mixedCollisionShortHit1225 a b c) : GridSpan a b c (expected a b c)`、`direct_finite_box_iff_mixed_collision_residual1442 (P:Scope) : DirectFiniteRankBoxInputs0711 P ↔ DirectFiniteMixedCollisionResidual1442 P`。元真top・旧mixed補集合に加え短門条件を除く直接3箱の同値を実供給。長門・全箱閉鎖ではない。
- 全般幅例外元物理出口 `width_exception_grid1405`、一般 `width_short_strict_step1405 {a b c:ℕ}(ha:4≤a)(hab:a≤b)(hbc:b≤c)(hc:c<a+b-2)(old:GridSpan a b c (expected a b c)):GridSpan a (b+2) (c+2) (expected a b c+a)`、jump basesへの還元を受理。旧GridSpan基点は残るので全幅自動証明とは扱わない。
- `RectangularH3.WidthStep.grid_seam_all1442 {a b:ℕ}(ha:4≤a)(hab:a≤b):GridSpan a b (L a b) (expected a b (L a b))`、`valid_width_seam_all1442`。
- `grid_five_all_short1442 {b c}(hb:5≤b)(hbc:b<c)(hc:c≤L 5 b):GridSpan 5 b c (expected 5 b c)`、`valid_five_all_short1442`。その中の c=b+1全幅、c=b+2偶奇を独立した新公式cutには数えない。
- 他の新幅ray：a=6,c=b+3,b奇、a=7,c=b+2,b奇、a=8,c=b+5,b奇、a=12,c=b+9,b奇。すべてStrictの条件下の無条件GridSpan、union Valid `valid_width_short_rays1442`。a5短辺とseamとの重複を区別。
- `early_short_consume1442 (Q:Scope)` は `(∀ {a b c}, Strict a b c → Q a b c → c≤L a b+4 → GridSpan a b c (expected a b c))` と、同じ前提に `¬shortEarlyClosedHit1442 a b c` を加えた命題との同値。追加Capなし。Hitはseam、a5短辺、4rayの和。元Q=ScopeRankTopGuard0711 P50に適用可能。firstAxesの L+5 以上の枝や全域earlyを閉じたわけではない。
以上は直接証人の追加、公式累積cutではない。旧Scopeでの非空増分・件数はユーザー指示通り未計算。

## 各担当の実供給（詳細な正確型は個別sourceと受理票）
A 短門は実消費まで終了、長門は原差列の読戻しとaligned literal scheduleを実 supply。全長門、共通(77)、同一m/d、箱B/C全域は別。
B `paper_gamma_consistency1405` 原Γ/Fの最大支配層上の実接触整合、`paper_contact_D1_movement1405` と `paper_contact_D1_lower1405`、`paper_contact_33_actual1405`、`paper_contact_719_actual_contra1405` を受理。同一原支持で実(33)を供給して旧算術矛盾を消費。最後に残る実Schubert条件 `max 0 (1+h*p-r*g)+k*(L-(p-g))*g≤p*(E-p)` と元実配置の条件。hP全称未完成。拡大Z=(Σ(T_i∩P0⊥))⊥の位置を原寸法で受理、hU全記録・共通原(48–50)は未完。
C M21終端完了。一般の古いAxisGraph多行の同一Γ,w実チャートと原Gale読戻し、半余りの整数period/colour予算を実消費する。適用は偶数d・特定L等の元条件であり、一般小欠損の無条件全域ではない。
D 上記幅例外から、同一rawの補償と実物理接列ランクを通過し、短辺の直接葉縮約を受理。未供給のjump基点・c=L+1..4・firstAxesの原L+5以上を残す。新a6奇b,d2に必要な(6,7,9;19)の外部GF2 bounded試験（32seed）最大377/378、満階数なし。数学的反例ではなく、Lean証明未着手、探索停止。
E 原ordinary whole/contig補間、marked frame ε読戻し、literal quotient injectivity、実同一P上のpair frame、実印依存速度のM d=0, N d=元moment−ordinaryを供給。元a4 b≥10全ordinary budget→実両side→GridSpan、およびpaired δ>0の二重根・二左核・分母一次・速度順序・交差は別義務。旧b<10は再走なし。
F 原半整除 §6.159–161：全傾きペンシル、generic fibre、二drop/共通直線代替→有限反復、原実残余基底の多項式係数読戻しを受理。実marked prefixを固定し追加点のみを変える最短経路の後続は最終受理票を優先。初期 marked receiver 予算・全同一raw実rank、Eq24実接列への戻し、GridSpan→hHalfは未完。

## 検証・再開
各部の厳密な型/仮定、公理一覧、source/object/strict/audit/K SHA、実時間/RSSは METRICS.tsv、ACCEPTANCE.tsv、各Sealsのreceipt/INPUT/必要ファイルmanifest、各Audit/LANE-*.ja.md、Operations/TICKET-STATUS-1442.json と EVENTログを参照。旧受理物はSHA照合のみ。新受理と条件付き/数値のみ/型失敗/時間停止/未起動を分ける。受理件数をH3進捗率に換算しない。
- 終盤の実受理追加：Aの `x2_long_aligned_full_literal1442` と `x2_long_aligned_full_span1442` が元実差列・ordinary列の全spanを同じ原標点・同じzero-mass独立のWで供給。条件 P=p+e=q*l, K=w+m*q≤p, 0<w≤q。全長門のd拡張・共通(77)は未供給。
- Fの `generic_fixed_prefix_guard1442` は先に実marked prefixを固定してから追加normal/third-factor標点のgeneric guardを供給。 `generic_mark_prefix_rank1442`（0<v<l, J*(q*l+v)≤k*l 等）と `mark_prefix_dim_budget1442` が実部分受信テストのgeneric全射、実核次元予算を供給。具体Dのprefix rank-nullity適用は時間/heartbeat停止、固定prefix上の物理Dとの同一性と全rank＋Eq24出口を残す。新しい半整除全域GridSpanではない。
- Eの実受信planeのM・元印速度、Cramer補正重み、元four-axisへのcolumn liftは受理。実scheduleからランクへのfull consumerはstrict/auditのみ受理、独立K startup二度17秒停止（同じ条件の第三回なし）。この条件付き止まりを無条件GridSpanとしない。
- 停止時追加：C AxisGraphGalePeriod1338 accepted（一般条件下の元marked Gale period）、残AxisGraphGaleColourCounts1338型未受理とHalfRemainderGrid1338未起動。E FourV24SideGeneric1442 accepted、元SideRaw一つのgeneric corrected kernel/side row rank。ただし actual side base witness/physical side最終消費未起動。C/Eとも新一般GridSpanは未受理。

## 最終実測（15:08 STOP、in-flight完了）
Distinct sealed paired module receipts 84 (includes diagnostic and exact replay, not proof percentage)
strict: sum 302.882s; peak 3280160 KiB
audit: sum 174.320s; peak 3222804 KiB
kernel: sum 531.962s; peak 2881100 KiB
dispatcher results {'accepted': 84, 'not-accepted': 83}
hold event sum 1444.584s, external wait event sum 30.220s (not wall clock)
first to last dispatched/result wall 1518.583s
new optional pending tickets withdrawn 8
上記は正式受理票84（証明率ではない）、失敗83は型・時間・入口不足等を含み、全て同一数学的障害ではない。待機やholdのイベント和は壁時計でない。STOP前投入済み未実行8件は退避、元ソース/入力と再開用manifestを保存。K-only診断で本体未受理の票はこの正式84へ不算入。最終受理資料のみ研究ブランチ保存。全13葉の全域閉鎖0、公式cut増分0。
