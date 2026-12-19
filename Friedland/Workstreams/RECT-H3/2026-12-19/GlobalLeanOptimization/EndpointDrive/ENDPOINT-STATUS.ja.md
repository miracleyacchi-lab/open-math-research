# 長方形H3 第4版：無条件出口優先の作業記録

第4版・担当・既存検証を維持。公式提出なし。既存2,606区間の受理と検証済み幅の再生は行っていない。

- paired配送：第一軸25の全75幅を closedWidthMass25 一つにまとめ、厳格Lean・独立カーネル両方で検証。整数集計で1,252形式。メモリ上限に当たった4幅ブロック (a=25,b=94) だけを幅数2の2ブロックに分け、両方合格。次の第一軸26の26～33も両検証。旧別4幅と合わせ、この切断時点で全87幅・1,382形式の配送入力。全域と実マスク・容量・需要まで含む GridSpan は別。
- CORE_FANS：CoreFanHVertResidualProbe と CoreFanHVertSelectedBaseProbe の独立カーネル再生も通過。両方標準3公理のみ。前者は実物理成分の残差から選択済み列クラス、後者は固定基点の正規化相殺から残差側入力。同じ614の選点で既存hRealと一括して596を適用する証明は未検証。
- Hall pilot (25,25,55)：元arbitrary-marginの整数群割当を再現。rank=334、95群、最長6、特殊二ペア極限0、紙面の容量不等式の最小余裕221。これは実接空間証明ではない。並行する短い純色グループの PacketGroups.group_rows → reserve_variable → grid_of_placements を優先。reserve_variable は厳格・独立合格、代表GridSpanはこの記録を作った時点では未合格。
- 狭幅：実import閉包の再生継続。NarrowFinal28、U35Final の独立合格を保持。MidLowerResult、SmallLowerAssembly27、MiddleFinal28 はまだ合格を確認していない。実引数を使ったchild組立は MiddleFinal28 の成功後のみ再生する。第三ギャップと他の行は明示的な条件。

## 実幾何の残り

- WIDE/G28：O1の共通射影パラメータ上の非零双線形形式の排除が必要。階数別の条件数評価を最優先、実同時化までは既存。G28の非共有経路は再試行しない。
- BRAID：105行の既存両検証を維持。owner23を共有パリティ位置に入れ、先の5スロットの階数を保つ作業を進めた。全25受信先を統合したGridSpanは未達。
- PROJECTIVE：既存133のactual Gale supportMotion で143の階数費用を供給する接続が厳格Lean合格。代表(25,100,500)では、物理費用と移動下界だけで矛盾する整数式を切り出した。固定物理点でその費用を示す必要があり、無条件SpanAtは未達。
- ElevenCore：固定53本は再生せず、元18成分の有限体満階数証拠が既存ログと一致（Lean証明ではない）。実ブロックの同一点変分から六グラフの hDense、全物理記録のファイバー上界が残る。
- largeFirst、UPPER47、smallDeficit、outer、early、firstAxes、smallWide は第4版で特定済みの実幾何の残存義務を維持。この記録では新たな全域出口を主張しない。

メモリ上限は引き上げていない。公式サイズ・実行時間に適合したとの主張はしない。
