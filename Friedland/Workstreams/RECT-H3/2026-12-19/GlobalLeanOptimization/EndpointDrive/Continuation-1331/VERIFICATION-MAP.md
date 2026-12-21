# 受理証拠の地図
どの新規行も公式 cut ではない。完全型と名前空間は指定の .lean の宣言、公理・終了値は隣接する strict/K 原ログ、受理ハッシュは各 manifest を参照。測定はログ記録順でStrict/K、単位は秒とKiB。

| 入力・証明 | strict / 独立 | 原ソース・原証拠 |
|---|---|---|
| D8実W0 行0列8–15、同じ C375 を共有 | 3.300 / 3.543；3,249,008 / 2,780,032 | Verified/D8Spaced/D8W0Spaced1331.lean と log/ |
| D8新規実重み | 4.270 / 5.158；3,372,948 / 2,950,780 | Verified/D8Spaced/D8W0Weight1331.lean と log/ |
| D8実線形演算子の標準列等式 | 3.250 / 3.540；3,129,988 / 2,706,428 | Verified/D8Spaced/D8W0PhysicalColumn1331.lean と log/ |
| D8保存Qと保存Nの343積（物理等号なし） | 11.340 / 8.867；3,175,404 / 2,850,648 | Verified/D8Spaced/D8W0SavedQN1331.lean と log/ |
| D8保存LQの試行 | strict 22秒枠で124、独立未実施 | Replay/D8Spaced/STATUS.ja.md と Diagnostic/ |
| BAND 先頭実スライス行2の4係数（窓0のhAとは別） | 5.973 / 4.022；3,195,732 / 2,713,300 | Verified/BAND/Hk0Actual/ |
| BAND 真の対ピボット行134の2係数と保存LU | 2.606 / 3.288；3,125,404 / 2,698,428 | Verified/BAND/ActualPivotTail/ |
| HIGHER 元の予備行の衝突なし配置と幅3座標 | 2.751 / 3.648；3,349,036 / 2,949,440 | Verified/HigherSlots/HigherActualT0SlotPlacement1331.lean |
| HIGHER 元のスカラー基底と同一スロットの読戻し | 3.107 / 4.094；3,350,244 / 2,950,456 | Verified/HigherSlots/HigherActualT0SlotRecord1331.lean |
| G7 一線形方程式の非零ピボット読戻し・非零制約・厳密自由度 k−1 | 2.703 / 3.317；1,752,420 / 1,476,792 | G9/ThirdG7EffectiveChart1331.lean と strict/K ログ |

GitHub上で `.tar.gz.part00`, `.part01`, … と分けた場合は番号の昇順にバイト連結して、展開前に `ARCHIVE-SHA256SUMS` を検査する。受理オブジェクトの復元用でありLeanの再走は不要。

追加受理：
- D8実W0の行0先頭16係数→保存Q（D8W0ActualAnchors1331）2.550 / 3.027、3,161,888 / 2,730,804 KiB。元archiveBankの Ntop・自由部分（D8W0ActualBank1331）3.134 / 3.363、3,186,944 / 2,755,284 KiB。
- BAND続きの原ログ・全宣言型は Replay/BAND/STATUS.ja.md と Verified/BAND/ 以下。hA、hPair、hK0は相異なる命題。
- 元G7の非零成分による有理チャート `RectangularH3.ThirdG9.g7_actual_diagonal_chart (L : (I → K) →ₗ[K] K) (i : I) (hi : g7LinearCoeffs L i ≠ 0) : {y // L y = 0} ≃ ({j // j ≠ i} → K)`（体K、有限I）。G9/ThirdG7ActualDiagonal1331.lean、Strict 3.047 / K 2.984秒、2,026,396 / 1,729,288 KiB。`g7_step_exact_budget` は G9/ThirdG7StepBudget1331.lean、Strict 2.525 / K 2.657秒。全て許容公理内。

G29最終744は G29/Final744 の Actual744Joined・Prefix744 原ソースと厳格/独立の原ログ、G29/ACCEPTANCE-20261221T044543Z-22sealed.tsv と G29/SNAPSHOT-20261221T044543Z-22sealed.md。窓全体 strict 125.583s / K 103.943s；wait 0.096s / hold 231.430s。
