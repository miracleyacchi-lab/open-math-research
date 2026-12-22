# SMALLDEFICIT — P32全幅下端飽和消去・奇数a=5差2の新規無条件領域
2026-12-23 05:34継続分。既受理 odd/even底辺の再検証なし。公式提出なし。

## P32の厳密残存義務（全幅）
- `RectangularH3.Backwards107.no_lower_clamp_small_deficit_p32_all0534 {a b c : ℕ} (hs : Strict a b c) (hSmall : deficit a b c≤3*b) (hTop : c=smallRankHigh0225 a b (expected a b c)) (hLo : smallRankLow0225 a b (expected a b c)=b+1) : ¬scopeAfterEvenFiveBottom0450 a b c`。P26の独立合格済み全幅 `p26_top_lower_clamped_actual_family0258` を直接消費した。これはa4のSpare、短幅a5の既受理FirstAxis556およびMatchingを含み、a=5,b≥10,c=b+1を供給する。P32では両パリティの実GridSpanが既に公式除外済み。短幅を再計算せず、全幅で真のrank-topの下端クランプが空であることを証明。object `9857bb9c170b62b49f3575fe3f109e5088d3cf06214f903a42494fa4777a2327`、strict7.930s RSS3425944KiB、audit2.875s 3393504、K5.119s 3076056、許容3公理。
- `RectangularH3.Backwards107.p32_small_deficit_exact_arithmetic0534 {a b c : ℕ} (hs : Strict a b c) (htop : c=smallRankHigh0225 a b (expected a b c)) (hp : scopeAfterEvenFiveBottom0450 a b c) (hd : deficit a b c≤3*b)` は `b+1<smallRankLow0225 a b (expected a b c)`、`∃s,0<s ∧ s<L ∧ (E=L+s ∨ E=2L+s)`、`c=rL/E`、`(rL)%E < (r%a)*L b c`、`(rL)%E < (r%b)*L a c`、`0<E%a`、`0<E%b` を同一原Scope/真のrank-top上に供給。P31の受理済み残存算術を正しくP32へ射影。object `9b313d0fa90547dbf5b76fbfa1e15a6a62741b8cc149b478aa873911fc1d7b89`、strict3.406s RSS3435528、audit3.283s 3394348、K5.827s 3076820、3公理。上端飽和・全幅下端クランプの外側だけが残る。新規除外数をこれら単体で水増ししない。

## 新規無条件領域：奇数幅、c=b+2
- `RectangularH3.expected_five_gap_two_odd0534 {m : ℕ} (hm : 2≤m) : expected 5 (2*m+1) (2*m+3)=5*m+2`。
- `RectangularH3.StarBlocks0338.gap_two_star_grid {n : ℕ} : GridSpan 5 (5+n*2) (7+n*2) (12+n*5)`。
- `RectangularH3.StarBlocks0338.gap_two_odd_grid {m : ℕ} (hm : 2≤m) : GridSpan 5 (2*m+1) (2*m+3) (expected 5 (2*m+1) (2*m+3))`。一般無条件、先行の底辺c=b+1とは別。object `4897d15d69073a487d746c628206c7a0be5b6b5e6f73ae5b0a8b54cc20ceec7b`。strict2.033s 2585752KiB、audit1.941s 2556340、独立4.906s 2260588、標準3公理。
- `RectangularH3.Backwards107.valid_five_gap_two_odd0534 : Valid fiveGapTwoOddHit0534`。Hit(a,b,c) := ∃m : ℕ, 2≤m ∧ a=5 ∧ b=2*m+1 ∧ c=2*m+3。object `eba9e736a78088e89f5bf45a45ca57fad42636dae6be2f8d7187edfa2f7b5e3a`。strict2.352s RSS2793084、audit2.165s 2771548、K4.765s 2464120、標準3公理。
- 真の旧残存非空性 `RectangularH3.Backwards107.five_13_15_p32_live0534 : Strict 5 13 15 ∧ expected 5 13 15=32 ∧ 15=smallRankHigh0225 5 13 32 ∧ scopeAfterEvenFiveBottom0450 5 13 15 ∧ Cap scopeAfterEvenFiveBottom0450 5 13 15`。原1104→P37（旧奇数/混合Pencil条件の厳密整数t,u排除）→P4/P24→P27→P30→P31→P32の型付き逐次証明。object `1df28e690a62c8a09ef389a1abed156fbee5b703c2d38f18e86a3c4c168740a0`、strict3.136s RSS3436144、audit2.818s 3399028、K5.578s 3081524。E=33=2L+1で非飽和、旧P32の真のrank-top。全mが旧Scopeに残っているとは主張しない。

## 実幾何証明の依存鎖
同一物理支持の小型core(5,5,7;12) および新2×2葉付きlocal(5,7,9;17)。mod5 seed1の実行列に対し core 204/204 packed wide words·175/175 projected rows、local 357/357 packed words·140/140 projected rows の全数が厳格・独立受理。外部計算とLeanを区別し、有限体→実整数→複素数の既受理soundnessを実消費。新しいXYZ-onlyの物理marksを元の有限証人と読戻しし、共通 `gap_twoP` 上の `gap_two_core_seed` (full_row_surj を直接使用)、`gap_two_local_seed` (実row map と元col equiv) を実証明。既受理 cross witness + common nonzero open star assembly を消費して任意葉数に拡張。旧底辺の証明書は再検証せず、今回の新有限証人は実際に全チェックした。
外部候補 core(5,3,5;7) では有限体サンプルで最大74/75（local100/100）に留まり使用しない。これを一般数学的不可能性の定理とは扱わない。5×5×7;12 seed1の受理ルートを採用。

## 公式根の実消費
root担当の `GapTwoCutP320534` にて `RectangularH3.Backwards107.official_after_gap_two_odd_0534 : H3Exact ↔ Ends scopeAfterGapTwoOdd0534` を実消費。
`scopeAfterGapTwoOdd0534 := afterHit scopeAfterEvenFiveBottom0450 fiveGapTwoOddHit0534`。
native root object `a59b040f820a6a0235bf0cfb52c5978fc09db6e6645fa819bffce1e1143eb0eb`、strict2.735s RSS3432212、audit2.395/3398936、K3.537/3080328、3公理。新しい公式cutはP32と新Hitの交差のみ、旧Scope/祖先Capの量化を保持。空選択復元と遠隔保存はroot担当による。公式提出なし、H3全域は未完。

## 計測保存
受理45件（05:55時点、追加の純算術オプション `FiveGapTwoTop0534` はPENDINGであり新規GridSpanや公式cutの依存に不要）。純strict139.578秒、audit102.627秒、K248.804秒、最大RSS3436144/3399028/3081524KiB。この受理数は達成率ではない。未受理失敗ログ・外部原データ・生成器・証拠SHA・依存・待機を保存する。既受理原証拠の再検証なし。すべて標準3公理、固定資源で実施。
