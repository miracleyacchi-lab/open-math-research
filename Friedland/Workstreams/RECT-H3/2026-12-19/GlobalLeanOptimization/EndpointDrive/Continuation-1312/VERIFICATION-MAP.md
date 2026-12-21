# 検証と再開
基準6c9d50dd1f2e15dc3c1edc76767964f71fec98ae。既受理は凍結。
固定Lean4.33.1、strict -j1 -M3350 -DwarningAsError=true、独立leanchecker -v。
許容公理は propext / Classical.choice / Quot.sound。公式提出なし。

| 系統 | 検証 | 次の前提 |
|---|---|---|
| 高欠損 | [module実測・再現](Diagnostic/HighModuleProbe/STATUS.ja.md)・[歴史根の監査](Diagnostic/High/OFFICIAL-GRAPH-A-C.md)・[3対象の非重複](Verified/HighScope) | 旧依存閉包と公式合成、再試行なし |
| G29 | [封印・ソース](G29)・[最終出口](G29/EXIT-AUDIT.md) | 原実行列・境界・Padéの全窓と第一残差det |
| D8 | [物理8係数](Replay/D8Packed/STATUS.ja.md)・[汎用checkerと物理pivot消費](Replay/PackedBound/STATUS.ja.md) | 物理対、全fresh、61窓の核片包含 |
| BAND | [実行9の6係数・対照](Replay/BAND/STATUS.ja.md)・[Scope/cap算術](Replay/BAND/ScopeAudit) | 実hAと実対pivot、AN、スライス、carry |
| HIGHER/FIVECORE | [正式な消費側](Replay/Higher/STATUS.ja.md) | 同一rawの必要Schubert多項式・実ラベル |
| G9 | [rank-r正規化チャート](G9/README.ja.md) | donorのG7/G8入射チャートと実射影 |

保管アーカイブの .partNN は番号順に連結後 ARCHIVE-SHA256SUMS と内部manifestで照合。
診断、厳格timeout/OOM、独立未実施は受理証跡とは別。無条件GridSpan・公式除外なし。
