# 長方形H3 Continuation-0534（2026-12-23 JST）
基準（親保存）63fa8780d760b677d730aae6266a075787344a27。研究ブランチ research/rect-h3-global-lean-plan-20261219 のみ。第4版・統合稿・V24・既受理原物固定。H3Exact全域は未完成。公式提出・PRなし。

## 新規公式根 P33
`RectangularH3.Backwards107.official_after_gap_two_odd_0534 : H3Exact ↔ Ends scopeAfterGapTwoOdd0534`
`scopeAfterGapTwoOdd0534 = afterHit scopeAfterEvenFiveBottom0450 fiveGapTwoOddHit0534`。
`fiveGapTwoOddHit0534 a b c := ∃ m : ℕ, 2≤m ∧ a=5 ∧ b=2*m+1 ∧ c=2*m+3`。
`RectangularH3.StarBlocks0338.gap_two_odd_grid {m : ℕ} (hm : 2≤m) : GridSpan 5 (2*m+1) (2*m+3) (expected 5 (2*m+1) (2*m+3))`。
`RectangularH3.Backwards107.valid_five_gap_two_odd0534 : Valid fiveGapTwoOddHit0534`。
全幅の無条件実幾何。core 204/204 words・175/175 rows、local 357/357 words・140/140 rows。物理同一seed、元軸読戻し、full-row-surjを実消費。外部数値を信用するだけではない。
実P32の真右端 (5,13,15;32) は元Scope+Capまで両検証。よってP33は実非空の新切断。
native/fresh 同一 olean SHA256 a59b040f820a6a0235bf0cfb52c5978fc09db6e6645fa819bffce1e1143eb0eb。
空選択再構成：6925 main、11715 companions、未解決header frontier 0、新規35。delta SHA256 aba79d3d6995965ac39b32a18f3daabb3b3b93e1c2627a7165d6fb133d492824。
`official_p33_iff_all_rank_tops0534 : H3Exact ↔ P33AllRankTopInputs0534`、
`official_p33_iff_rank_top_leaves0534 : H3Exact ↔ OrderedRankTopLeafInputs0411 p33OrderedHits0534`、96切断。
P33GlobalRankTop0534 olean 9d65a8bc65f830ad497d85cf0bcdcd8016b345828411d8cf69ba0ea77698d333。
各定理の正確な宣言・原証跡は Verified/ と Seals/、および Audit/DECLARATION-TYPES.txt を参照。

## 中央X.2
元物理record、(74)次元予算、受け手平面、同一raw H0/jの例外rank、元ラベル通常列とRado選択、元台帳→実Hallを接続。
`RectangularH3.X2.x2_actual_marked_short_hall_original0534` は六相異ラベル、marked i/j・unpointed g、短枝、実(74)/(78)、X1、基本列容量δ≤roster.card 等の明示整数・ラベル条件から元rawのt、SY、NativePivotGuard、選択s⊆rosterについて normalized physical core span ⊔ ordinary selected span=⊤ を得る。外部Ui/Ug/P/physや局所rank仮定なし。
source ca30f5016571329f55807ae2153aa5c192a16fe82f78a09a37055bea37167891、object fb38a9baf5e7e39f9c62fc306d778c201e4799addb8fd05018a11e709ef834ea。strict7.431s/2688584KiB, audit1.853/2453744, K4.204/2192244。標準3公理。
旧同名77宣言の重複を原SHA照合した公開型の薄い互換providerで解消。R7 strict+auditのみ、K17.007秒停止。R8 H0/例外→全選択Hallの真の分割と一provider overlayで strict5.022s/2545900, audit1.589/2449700, K4.506/2178808、同定理型受理。
残り：全受信者の同一raw実現、長枝・正次元・starless/pointed、衝突ラベル、非基本列/carry、w/r=0、h0/hRead実行列の全体。同一局所spanを全体GridSpanとは扱わない。

## 一般算術・有限箱
下端clampの全幅空性 `no_lower_clamp_small_deficit_p32_all0534`、厳密非飽和剰余条件 `p32_small_deficit_exact_arithmetic0534` を合格。P33はP32の子Scope。smallDeficit全域の閉鎖ではない。
P32実Scopeの真右端・E=t(L−t+1), 6≤t, 2t+1≤a,L≤c なら余り零 `p32_rank_top_g9_gap_remainder_zero0534`。既存wideG9切断の正確な消費であり新規cutなし。狭幅等は範囲外。
`rank_top_threshold_iff0534`、`rank_interval_box_inputs_iff0534`、`official_p32_iff_rank_interval_boxes0534` を受理。有限3箱のrank候補は expected(a,b,L+5) ≤ r < (a−3)b。非空窓・祖先全否定を保持。下/上・centered/upper、braid/projectiveの境界を階数で判定可能。外部集計は候補上界であってlive件数ではない。
残る無限6葉・有限7葉の完全な全称GridSpanは未供給。13葉完結0、全rank-top未完。

## Early / firstAxes
(7,7,17;29) のP27実Scope+Cap・真右端は合格。P32/P33の全切断不所属は未確定。Grouped予算での幅/所有者/配送必要条件と有限Boolean判定の健全性は合格したが、最初の閉計算 shardは厳格22秒停止、K未実施。外部候補ゼロをLean空性に数えない。a9 affineは検証結果を別記。

## BAND91
GridSpan 13 13 91 134/Valid・42窓4終端61carrier固定。P33真所属 `band91_live_p33_0534` は合格。E95軽量化を継続、P33/D27 union7088,common6774,11715 companions、E105の静的投影は実測RSSではない。全E header/最終BAND91公式cutは未完成。

## P33の最新全称箱consumer（実受理）
`RectangularH3.Backwards107.official_p33_iff_bounded_rank_inputs0534 :
 H3Exact ↔ RemainingUnboundedLeafInputs0450 (orderedRankTopGuard0411 p33OrderedHits0534) ∧ FiniteRankBoxInputs0450 p33OrderedHits0534`
さらに `RectangularH3.Backwards107.official_p33_iff_gap_filtered_rank_boxes0534 :
 H3Exact ↔ RemainingUnboundedLeafInputs0450 (orderedRankTopGuard0411 p33OrderedHits0534) ∧ P33GapFilteredBoxInputs0534` が実受理。
後者は三箱のexact rank区間、非空window、96祖先の全否定に加え、すべてのt≥6,2t+1≤aで exact gap E=t(L−t+1) なら (r−rankTop)%(t−1)=0 の必要条件を持つ。真のP33 Scope+Capから数学的に供給。別の公式切断ではなく、既存wide G9領域を明示的に除いた全称有限入力の同値。
strict3.342秒/3453716KiB、audit3.040秒/3408908KiB、Kは原ログを参照。上限の変更なし。
`p33_gap_two_new_rank_top_example0534` も実受理。実 (5,13,15;32) の旧P32所属・真右端・新Hit・新P33非所属を同じ定理で確認。

追加受理：`RectangularH3.X2.x2_actual_marked_short_hall_original_generic0534`。
上の原(74)/(78)/(X1)・短枝、六相異ラベル、marked i,j, none g、基本列容量、同じe/eZの明示条件下で、固定のSYと固定選択s⊆元rosterが存在し、元Raw上のGeneric条件として、元NativePivotGuardと同じ固定sを用いる normalized physical row のcore/ordinary span=⊤ を得る。拡張free-third空間での rank をそのまま代用せず、実固定選択列の多項式rank-openへ読み戻した。
source 2ed9eb3be22ec9117adc25999b40b5ae15b6add3146cb91f3602b646f84e78c8、object b9ee845d0f9d71be65e399982c11caa3e6ec895b9b6587d57a6781d73b9f147c、strict4.526s/2533564KiB、audit1.983/2459404、K4.211/2177080、標準3公理。R1は未使用binderのlintのみ、R2で修正し受理。
これで当該受信者枝について同じrawのGeneric rank条件を供給したが、他の受信者枝・全受信者の共通開条件・最終h0/hReadは未完。

Early追加：`RectangularH3.EarlyTransport46.grid_odd_nine_t3_0534 {m : ℕ} (hm : 111≤m) : GridSpan 9 (2*m+1) (2*m+11) (expected 9 (2*m+1) (2*m+11))`。実アフィンGroupedBudget全幅（expected=9m+12）受理。P30既存grouped hitの範囲のため新cutに数えない。
`five_gap_two_odd_rank_top0534 {m:ℕ} (hm:6≤m)` も受理：Strict、c=smallRankHigh0225 5 (2m+1) (5m+2)、E=2L+(m−5)、E≤3b。非飽和の無限族として真右端であることを一般算術で確認（各mの旧Scope生存をすべて主張するものではない）。実新規切断の具体証拠は(5,13,15;32)。
`RectangularH3.Backwards107.no_odd_nine_t3_shape_p33_0534 {b c : ℕ} (hb : 223≤b) (ho : b%2=1) (hc : c=b+10) : ¬ scopeAfterGapTwoOdd0534 9 b c` も実受理。object920bbe76e0e58d7b5691235e32c8e5174ea6ccc54b4ba6f1462dcb3fab385339、strict2.843s/3446760KiB,audit2.851s,K4.750s/3087452KiB。既存P30 grouped cutの実被覆であり、新規公式cutではない。
P33 native: strict2.735s/3432212KiB, audit2.395/3398936, K3.537/3080328。
P33 fresh: strict2.639s/3437684KiB, audit2.146/3402676, K2.734/3085808。closure manifest SHA 86863af849a971a25a0be25d5ef675ff46554f0fc0ef36f0319cbbac721a7e64。
P33GapFilteredBoxes0534 K5.189s/3092860、object9ffdcf550f5faa8047c2b358854582873cae2b2cdbb4f024ab75773379f06b1b。

## 終了時点（06:02 JST）
BAND E95=50/106群（基準33/86、必要宣言集合7565は不変）、195/368元module全体、2880/7565decl、旧36406072B→新22767472B（完了部分のファイル容量、RSSではない）。次は Band95CompactE0258G11Part00。事前分割の初期5組10半分は全て初回合格、G11 prefixはstrict/audit合格後K17.112秒停止。元run_cmd境界31+33に分割し、両方受理。計画SHA e9034e46eaa69fd02af0477493ad2aff02cae0e66c38d21c2981f1708d7841ea。新E全体のheader-only試験・native/fresh BAND91 cutは未起動。P33上のBAND91 live object5a4e473aa6ee5c82ab8147fb2a614c069eb3b5ec355fc253dec881902c1cc8d6（strict2.552/audit2.121/K6.680）固定。
補助の原chart labels取込みは厳格型失敗、受理なし。元e/eZの選択等は引き続き元台帳条件から供給する。古い待機中の(77)・実row読み戻しの一部が実行されたが、元全行列の h0/hRead には未接続。個別結果は原ログに分けて保存。
共有dispatcher STOP、開始以降全 dispatched 終了・未完イベント0。原ロック・資源上限維持。最終結果の測定値は METRICS.tsv と Operations/MEASURED-SUMMARY.txt の実測を優先。
