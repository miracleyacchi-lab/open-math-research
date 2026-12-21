# 検証と再開の索引

基準コミット `0244604b74559661a5cd62201e63938354e3eab7`。
Lean 4.33.1、strict `-j1 -M3350 -DwarningAsError=true`、独立 `leanchecker -v`。
許容公理は propext / Classical.choice / Quot.sound のみ。
最新版の合格位置と公式除外の有無は [STATUS.ja.md](STATUS.ja.md) を参照。

| 担当 | ソース・原ログ | 次に必要な証明 |
|---|---|---|
| 高欠損 Case 3a | [厳格・独立の再リンク証跡](Replay/High)、[依存差](Replay/High/ACTUAL-SOURCE-DAG.log) | 凍結した旧公式根と同じ命題を新依存閉包で最後まで合成。静的なヘッダ削減は最終RSS実測ではない |
| D8 | [実の終端係数](Verified/D8TerminalLocal)、[各行実測](Replay/D8TerminalLocal/STATUS.ja.md) | hArm・終端と、先行窓を通す同一原配置の hPair / hFresh / hKernel を区別 |
| G29 | [552の走行記録](G29/RUN-OBSERVED.log)、[短縮条件の正式消費側](Verified/G29Vector)、[数値監査と必要実証明](Replay/G29Vector/README.ja.md) | 両端定理まで受理された境界だけを数える。ベクトル代替経路は厳密な物理加重和と残観測が別途必要 |
| BAND | [実同一帯の左積・三角積の比較](Verified/BAND) | 全実正規化行列・全AN・物理核同値と窓鎖。pilotとD8を同じ行列として扱わない |
| HIGHER/FIVECORE | [実核基底とラベルの追加](Verified/Higher)、[実配置図式](Replay/Higher/ACTUAL-CHART.ja.md) | 共通原配置の全ラベルで固定のSchubertテストが非零 |
| 一般G9 | [根基の階数と実ラベル](G9/README.ja.md) | G8通常入射を含む原配置の同時階数と全接写像への輸送 |

`Pending` は未受理の入力、`Diagnostic` は失敗や試行等の記録。
`Archives` や系別の `*.tar.gz.partNN` は番号順に連結し、
[ARCHIVE-SHA256SUMS](ARCHIVE-SHA256SUMS) および内側のmanifestで照合する。
維持対象となる既合格論文・証跡は上書きせず、公式提出・PRなし。
