# SIX_ONE: 実配置から無条件出口までの再開順
- 固定ツールチェーンと共有ロックは既存のもの。受理済み module は再実行せず、同一の raw-pass receipt に対応する .olean を読む。
- `SixOneActualReceiverCommonRaw`（6受信先）→ `SixOneActualReceiverCommonInvertible`（所有者・第三枠）→ `SixOneActualReceiversOnePhysical`（原ラベル、節点、速度、除去第三商）。同じ p で hO、hT と6受信先の全射性を取得する。
- `SixOneActualAllLabelPivot` → `SixOneActualAllPivotGuard` → `SixOneActualPivotWeights` → `SixOneActualGlobalWeight`。偶数所有者に既存の非零倍率を保持した literal cofactor、奇数所有者にゼロ重みを置く。両所有者への全 pivot rank は別に供給する。
- `SixOneActualStitchedPacket` → `SixOneActualPacketKinematics` → `SixOneActualPacketRates`。同じパケット内だけで節点の相異性を使い、異パケットでは中心差を使う。A/Bとも原ラベルの局所比を保つ。
- `SixOneActualLiteralSubbanks` に上の同じ p と物理行列を入れる。6原受信先への写像を明示表で運ぶ。既存 `SixOneActualD1BankReadback` と `SixOneActualD1BankOnto` だけで列順を替える。
- `SixOneActualPivotLineOutput` → `SixOneActualPivotPhysicalOutput` は原ピボットの全射性を2つの所有者直線を加えた全射性・核の比例式へ戻す。先頭成分の非零性は幅2以上の全射性から出す。
- `SixOneActualD1ZeroEta` は同一の6実受信 bank と `actualLimit_disjoint_rank` をつなぐ。`SixOneActualUnconditionalGrid` ではガード積を選択した同じ p でこれらを統合し実 `η` へ運ぶ。`SixOneActualCriticalGrid` は b≥27、a=6、deficit=2b+1 の公式算術へ読戻す。地域の草稿や残存同値はH3全体の完成ではない。
