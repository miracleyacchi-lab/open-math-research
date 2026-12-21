# 検証・再開索引
基準は 50e3374c479c79d717062a09b9eb25356803ed8b、第4版・旧合格成果は変更なし。
Lean 4.33.1、strict `-j1 -M3350 -DwarningAsError=true`、独立 `leanchecker -v`、
許容3公理のみ。新規公式除外なし。

| 系列 | 今回の受理証跡 | 境界 |
|---|---|---|
| 高欠損 | [実際の再リンク](Replay/High/CHECKPOINT-final.log)・[OOM原ログと依存調査](Diagnostic/High) | 32新規＋2再利用、Valid受理。最終公式根は同じ2-importヘッダでOOM。独立未実施 |
| D8 | [片方向出口](Verified/D8OneSided)・[固定トレース／第0窓実行列行5](Replay/D8FixedTrace/STATUS.ja.md) | 同じ余法線の全履歴維持。元の物理対、375スライス、先行61窓の包含は別途供給。単純な選択行削減は0 |
| G29 | [時系列証跡](G29) | 物理・境界・Padéがそろった受理時点と、重み付き1座標試験を区別 |
| BAND | [条件付き前進・実C9](Replay/BAND/STATUS.ja.md) | CW照合／実左右積が残る。ANの成分再走なし |
| HIGHER/FIVECORE | [実チャートの3宣言](Replay/Higher/STATUS.ja.md) | 原raw上のhUと最終矛盾は未証明 |
| 一般G9 | [実ロスターの積分解と符号予算](G9/README.ja.md) | 可変rank形の射影とG7/G8のチャート被覆は未証明 |

アーカイブ部品 `.partNN` は番号順に連結し `ARCHIVE-SHA256SUMS` と内側のreceipt
を照合する。研究成果のみ。公式提出・PRなし。
