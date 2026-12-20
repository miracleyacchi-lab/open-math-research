# CENTERED-PLAN — 同じマスクから固定点の容量・配送を接続

**K**: CenteredLiteralPlanBands.lean（import CenteredPaintRunReceipt）の RectangularH3.Centered.FloorRoster.Plan.grid_of_literal_plan_bands。DonorBands D i g のhx/hyは D.paint i を二帯に分けた expandBits と flagsSeenBy の等式、hxx/hyyは同じ帯の admissibleBlocks。receipt で rawWeight を得る。公式 Strict から実収支と配送目標の周期を戻す CenteredCriticalBalance もK。幅 (25,76) の paired 19形式はすでにK。

**I (固定点のみ)**: 実装先 CenteredPaired204Endpoint.lean、import CenteredCap204Compressed。入力は同じ CenteredCap204BenchBase.actualPlan、同じ n=(26,103,204)、r=1651。compressed_cap204 だけでは容量でありGridSpanではない。実データが異なるPlanの代用は禁止。

    -- namespace RectangularH3.Centered.FloorRoster.NewBand26_103_204
    theorem exactGrid_26_103_204_band : GridSpan 26 103 204 (expected 26 103 204)

1. expected=1651 の自然数決定を使い、ゴールを GridSpan 26 103 204 1651 に書き換える。
2. grid_of_literal_plan_bands を actualPlan に適用し、Baseの ha, hn, hc, hp, hs を渡す。両 rosters は (reverse g 1), (reverse g 2) で、別の周順にしない。donorBands false / true の検証済み validU / validV を使う。
3. capの両receipt.dataを Plan.DonorBands.receipt_data, dataRuns, actualPlan.diff の定義等式で戻す。全gの同キーに対する compressed_cap204 を exact する。
4. mass の必要な不等式は ∀ g : Fin 26, slots g*cap g-(1651-size 1651 g-size 1651 (pred g)) ≤ runMoment (dataRuns false g)+runMoment (dataRuns true g)。同じ固定整数データで decide +kernel し、3と同じreceiptの定義等式で戻す。
5. BaseのKは再生しない。研究用にexportしていないprivate定数に依存する場合、子ファイルを別配置に切り替えたり証明を再実行して数値を重複させず、研究用の既存局所接続を利用する。公式提出用に内部名を参照する形は前提にしない。

**R**: 任意幅の実Plan.paintの容量供給、Hall/positive。配送の周期だけから容量を導かない。固定例の結果を全28,335形式、またはCENTERED全域に拡張して報告しない。

    lake env lean -j1 -M3350 -DwarningAsError=true -R src -o obj/CenteredPaired204Endpoint.olean src/CenteredPaired204Endpoint.lean
    lake env leanchecker -v CenteredPaired204Endpoint
