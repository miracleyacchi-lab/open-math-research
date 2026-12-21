# Case 3a: f=E−L の小さい枝

これは高欠損の合格済み幾何の外側。第三ギャップ専用 Archive の (c=a+b+1) 条件を外さない。先に全既合格の公式除外と交差する。

- (f=2..6)：旧 `RectangularH3.AxisGraph.Many.strict_through_sixth` を優先。固定ソース `Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave42/Sixth/DependencyDelta/src/Early45Terminal.lean`（旧ソース pin c6cab75e8… は以前の監査を参照）。直近依存 `Early39Fifth`, `Early45Realize`, `PairGhost39`, `PairDualSupply39` の互換 olean は本作業で未発見。旧 -M4600 の strict 合格は今回の -M3350/独立/公式合格に数えない。
- (f=7,8) と (f=9, L≥63)：同じ旧依存差分の `Early39Limit.lean` の `RectangularH3.AxisGraph.Many.rainbow_area`。(fmax(3,f−2)≤L) と、(2(L+f)+\binom f{\lfloor f/2\rfloor}≤ab+1) を渡す。小幅 f=9 の (L=51,54..61) は同資料の既存 `strict_dvd`、`Pivot.strict_pivot`、`exact_power`、`painted_grid` を使う候補。これらを復元・現行 consumer で検証する前に除外しない。
- (f=9) の算術上の例外候補：((a,b,c_{min}..c_{max};R)) は ((13,41,396..402;472),(13,42,407..413;484),(13,51,509..516;592),(14,50,541..549;629),(15,49,571..579;664),(16,48,600..608;697))。現在の公式残存との交差前の候補。個別 c の大量検証は不要。右端から `span_project_last` と `grid_of_complex` によって、小さい格子に戻す。
- 固定 D9 原稿の均等ブロック ((行,ラベル,反復)) の候補は順に ((2,13,1)+(4,27,17))、((5,34,7)+(6,41,6))、((1,7,1)+(5,39,15))、例外、((5,39,11)+(6,47,5))、((5,39,1)+(6,47,14))。((14,50)) だけ均等 DP の上限626<629なので、元の両側 Grassmann フィルタを右端 (c=549) で使う。既存の実幾何 Lean consumer は未回収。

復旧規模（固定 EDGES.tsv の非 Mathlib モジュールの推移閉包。名前の一致は再利用可の意味ではない）：Early39Limit 166 本に候補 12 本、Early45Terminal 967 本に候補 102 本。互換性は依存ハッシュで要確認。原ソースの SHA-256 は Early39Limit `445cc8fcdee3fad25c3fc2c61a7df1f22d6b617c5d08412bb6d353525308fea7`、Early45Terminal `87185071dc5c5d44247a069cde67a2da6dab17fc5d7691b71fdb2fefb92498ef`。
