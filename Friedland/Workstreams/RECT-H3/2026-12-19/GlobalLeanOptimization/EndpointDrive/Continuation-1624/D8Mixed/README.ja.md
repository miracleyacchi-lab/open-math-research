# D8縮約（研究用）
固定座標seed1、既存L2/L8、既受理 `D8Arm1552.sharedH` と同じ添字。外部行列rankは候補の出典のみに使い、Lean受理は log/*.accepted のソース・オブジェクト・厳格・独立4点ハッシュで区別する。BAND は別担当でこのキューと重複しない。

- 小98×96、行0全96成分：`D8SmallFoldR0M0To121624.lean` ＋ `D8SmallFoldR0M0To121624Entry.lean`。実縮約 `donorReduced1522 L H pi eta` に対する第0逆行の積を厳格6.497+2.947秒、独立7.059+3.410秒で合格。行0の追加計算をしない。任意の全未受理2範囲は `expand.py` と `run-small.sh` を使用。 `stitch.py` は計算済み行範囲の結合だけを生成する。
- 大392×392：`Large-data-unsplit-OOM.diagnostic` は hPi/全partitionを一つにした旧試行（厳格4.802秒・3,432,620KiB interpreter memory、Kなし）。8ドナーすべてのfree rows 49..56 と残行0..48は固定入力配列から照合済み。分割写像は同一数式を `finSumFinEquiv` として表現し、hPiのカーネル判定を別モジュールへ移動した。大の試算やB方式に不要なhPiは段階的にのみ検証する。
- 大Aは固定0行×16出力を `D8LargeFoldR0M0To21624` とその実成分消費で測る。大Bは同じ固定Rの先頭8出力×全392行を一度読み戻し、同じパネルに対する4逆行の積を別検査する。 `D8LargePanelData1624`、`D8LargePanelRead[0-7]1624` はパネルの1度限りの費用、`D8LargePanelArithmetic1624` は再利用可能な積側、`D8LargePanelActual1624` は両実成分を消費する。外部生成は候補と余りのみ。パネル結果を全Rの単射性と混同しない。
- `replay.sh` は通常の共有flock、MemAvailable床、-M3350、22秒Strictと17秒独立、許容3公理のまま。accepted済みチェックを繰り返さない。初回失敗ログは診断。
