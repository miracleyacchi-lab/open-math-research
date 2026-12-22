# BAND91 第2支持ブロック
固定入力 (13,13,91;134), seed1/lag0, p=1009、W11 (26,27) reset 後の同一実係数系。
既受理 source/olean/log は保存し再実行なし。別担当のW22・W33の独立 reset はこの連鎖の進捗と合算してプレフィックスと呼ばない。

現時点の第2ブロック実連鎖は W12 まで。証明：
RectangularH3.LowDeficit.BAND.band91_window12_actual_carry1858
  (z : Band91Coeff1858) (hz : Band91CoeffSystem1858 z)
  (hold : bandCarry1818 z 26 27 band91W11Post1858) :
  bandCarry1818 z 28 29 band91W12Post1858

W12 donor103 / 旧活動26（Fin9）/ 新規27,28 / 幅31 → 7自由。
Windows/Band91Window12Carry1858.lean source 3f35f43c6d25526197f4a57a35bdfaf8403c0eb47b8ad9913eca0adb4c2b9e87。
olean a5bcfffbe3b740d5505d086f64e493ae266493dedf5dc15e09d49705cc025cb2。
厳格2.807秒/2667952 KiB、公理監査2.356秒/2631416 KiB、独立3.704秒/2327532 KiB、guard保持9.007秒/共有待機0.006秒。ACCEPTANCE.tsv に各ログ完全SHA。
旧W12試行は生成器のオフセット名によるリセット条件の影響でFin9/Fin0型不一致。Diagnostics/W12-reset-shadow/に保存し、型正しい既受理旧readerは変更せず差分2モジュールだけを修正した。

次 W13 (28,29)→(30,31)、donor104、新規29,30、幅29→5自由、実入力をそのまま核→C→carry。第2ブロック終端 W21 (48,48, Fin0) 未完。固定点 GridSpan、新公式除外はなし。

## 21:02発行停止の確定
W13の受理はまだ Carry ではなく、共通packed C数値積 BandW13Physical1858Fast1858（object ecc4a4d774ecb2d14897628a15414e20f1fa76ff035debd28b692e3a601f5119）と元標点 arm29物理読戻し Band91ArmFast291858Physical（object d935afa8ce0a7a5610e24605075e5637a4f87629f7eadb817528ac87f7982c7c）。まず arm29 の核復元、arm30物理／核復元、donor104物理および旧活動28の同一読戻し。既生成の正規化を物理制約に接続し W13 Carry を実受理させる。W13+ watcher は停止済み。
別担当 W22/W33 各実resetは厳格・独立受理済みなので全体実窓は15/42（連続 W0–12 + W22/W33）、終端ゼロ1/4。第2支持ブロックは W13–21 の9窓と terminal が残る。固定点 GridSpanと追加公式切断は未受理。
