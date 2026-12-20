# 第4版の追加実装仕様：CENTERED・G29・EARLY

## CENTERED
- 第一軸35〜40の `closedWidthMass*` は許容幅全域の配送ターゲット受理。容量・実Plan・GridSpanの受理ではない。
- `CenteredRosterOrbitEndpoint.lean` の `WidthMass.atDonorPhase` を使えば、実ドナー添字 `i : Fin a` から s=((i+3)r) mod a を取り、gcd可除性と範囲を別に与えずに受理証明を取り出せる。一般補題と第一軸39での適用を検証。
- 残りの合成順序：`paired_all_mass_final` 用の残幅を合成 → 各ドナーの受理済みpacketと実ラベル列の一致 → その同じ `Plan.paint` から `DonorBands` と `receipt` を供給 → 各受信先の定数区間・サイズ・一次モーメントで `actualRunCap` と `runMoment` 下界を証明 → `FloorRoster.Plan.grid_of_literal_plan_bands`。受理済みpacketの存在は、単独では `receipt`、または同じマスクの容量を供給しない。
- 一般容量ゲートは変更しない。代表形式のコード `CenteredPaired157Actual.exactGrid_25_76_157_band` にある `capAll` / `massAll` の置き換え先はこの同一Plan構成。実行時の全ラベル展開・既済2,606区間の再検証は不要。

## G29
- `G29RouteLeading.lean` の `block01_surj_from_leading_and_rows01` は固定の実配置・既存の2×2共有部分を使い、次の二入力からBlock01の複素全射性を得る。
  1. `∀ k, Function.Injective (ordinaryLeading01 k).mulVec`。対象は先頭1,103列だけの正方行列。既存PLUの非零対角・三角性と、行置換された実正方行列との成分一致を `g29_plu_mulVec_injective` に渡す。
  2. `∀ k i, transposeRestricted01 reducedMod01 k (ordinaryPick01 k i) (literalSharedQVec01 k) = 0`。短い軸別リスト `xs : List Nat`（長さ24）と `ys : List Nat`（長さ46）を同じ実配置から読戻し、`ordinaryDot01_of_factorLists` に渡す。代替は実行列と全矩形PLUの一致を別途証明し、既検証の数値Uqを合成すること。数値Uqだけではこの入力を満たさない。
- 先頭正方PLU＋行ごとの読戻しを使う場合、余分な候補方向の列までPLU積一致の対象にする必要がない。比較すべき未確認コストは軸別照合と個別内積の合計。Block01も全38ブロックも未完。

## EARLY Gap2
- 固定形式 (11,17,28)、seed 7、既検証の `RectangularH3.Gap2Legacy.tiles_det_ne_zero : leading.det ≠ 0` を使う。元スクリプトは `2026-12-16/second-gap-and-donor-packing-limits/second_gap_residual.py`。ピボット選択と列順を変えない。
- 一致の目標（まだ未証明）：`gap2LeadingLocal.map gap2Residue = RectangularH3.Gap2Legacy.leading`。スクリプトと共通の整数 B, Z, V から、Hᵀ・O/Oᵀ・F の各11系列について1009で可逆なピボットだけを使い、同じ行基本変形を係数環上で再現する。傾きの分母 j-i は 0<|j-i|<10。行はドナー h・i・W_h の核添字、列はターゲット g・残差添字。剰余代表を直接複素数にキャストしない。
- その後の実読戻しは SECOND_GAP.md §5 が参照する FIRST_GAP.md §1・§5 の共同商・補正行。通常受信先の `second_gap_receiver_actual_rank99` だけでは共同63×61部の階数を供給しない。Geminiの受信先0と重複させない。

- gap2_det_complex_of_residue は、1009で可逆な整数分母の局所化から複素数へ単射で移し、剰余行列式非零を複素行列式非零へ送る。上記の61×61の成分一致は未証明。

ソースアーカイブ SHA-256: ff1af0051dacca021ea2dc685e1024652626d3b09cb6035da69f8af2beac2bfb
