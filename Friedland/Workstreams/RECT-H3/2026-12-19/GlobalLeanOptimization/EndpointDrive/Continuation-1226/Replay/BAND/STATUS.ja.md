# BAND pilot（D8の実行列とは別）
- 固定pilotの対行列、Fin 135 のピボット部分について、原物理行0・1および列0–7を2行の基本変形で正規化した。正規化後の先頭2×2は恒等。新しい全逆行列を作らず、保存した原対の行0・1の既合格読み戻しを直接使用。全135列の単射性とは別。
- 左積：RectangularH3.LowDeficit.BAND.pilot_left_physical_prefix1226 : pilotLeftPrefix1226 * pairActualPivot1015.submatrix prows pcols = pilotLeftPrefixOutput1226。Strict 2.846s, 3,122,492 KiB、独立3.297s, 2,695,436 KiB、標準3公理。受理物は Verified/BAND/PhysicalLeftPrefix。
- 135次の保存候補因子は下・上三角、全対角非零まで確認。Strict 29.766s, 3,168,632 KiB、独立3.690s, 2,152,836 KiB、標準3公理以内。因子が実ピボットの積となることは別。行134の8列でこの照合を行うpacked試験は kernel のメモリ例外でStrict失敗（19.421s、3,497,884 KiB）、独立未実施。再展開・再走しない。数値候補は真の物理単射性ではない。
- AN行0列4の９小計単一モジュール試験は50.095s, 3,159,192 KiBでタイムアウト、独立未実施。３小計ずつに分けた候補は別。各小計だけではANの受理数を増やさない。
- hA は未照合390/720。実hPair AN の前回未照合は4,586/4,590。全ピボット単射性、hPair両包含、実hK、無条件carry・GridSpan・公式除外はまだない。

## 再開
- Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。INPUT-PINS で既存の読戻しオブジェクトを照合し、受理済みの原行は再走しない。
- PilotFactors のオブジェクトは part00 から名前順に連結し gzip 展開、OBJECT.SHA256 と比較。これは公式ソースには含めない再開用オブジェクト。
- hA の390係数は行9と行12–23の全30列。物理row9の最初の5枢軸項と保存済み自由座標8項の分解を採用し、全N展開を避ける。構造式だけではhAの数を減らさない。
- ANの候補: 15語ごとの残余を確かめ、局所ブロックを3個ずつ検証し、9ブロックの和を元実式へ .trans で差し込む（全面rewriteを避ける）。この方式が全係数に速いとはまだ確認していない。
- 同じ2×8実帯の三角積（pilot_triangular_physical_prefix1226）も受理。Strict 2.679s, 3,122,236 KiB、独立3.721s, 2,695,072 KiB、標準3公理。左積とこの小帯の計算合計は6.143s対6.400sでRSSはほぼ同じ。性能差を一般化しない。全三角因子の展開は難所でOOMだったため、最終消費側に合う元実Aの局所正規化左積を優先し、AN側は別に供給する。
- ANの全９小計と実行列へのjoinを受理した。RectangularH3.LowDeficit.BAND.band_pair0_AN_col4_1226 : (pilotPairMatrix * pairPilotN) 0 (4 : Fin 34) = 0。Strict/Kの計算時間はPart0 2.622/3.621s、Part1 3.202/4.273s、Part2 3.059/4.131s、join 2.501/3.331s。受理は実係数１件のみで未照合は4,585/4,590。既合格セル0–3は再検査していない。hAの390係数とは別。全体GridSpanなし。
- 実Cの行9について win0_C9_sparse1226 を受理。既合格 win0_C_physical と同じ win0CRead を、5個の元ピボット項と既合格N_free=Iの8項に分解する。Strict 2.577s/3,115,492 KiB、独立3.478s/2,695,840 KiB、標準3公理。CW全係数の比較はまだであり、hA残390/720は変えない。
