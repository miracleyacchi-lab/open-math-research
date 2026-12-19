# CENTERED の代表形式を再生する

対象は `exactGrid_25_77_159 : GridSpan 25 77 159 (expected 25 77 159)`。この一形式では全25件の容量・支払いを実データから供給済み。Lean 4.33.1、mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。

1. 研究リポジトリを取り出し、`lake env lean --version` と pin を確認する。
2. 任意の試験ディレクトリへ、このフォルダの `replay-portable.sh`、`PORTABLE-SOURCE-ORDER.tsv`、`PORTABLE-ARCHIVE-SHA256SUMS` を置く。
3. 前段の `ExitConnections` から `CenteredRawArithmeticBase.lean.txt`、`CenteredRawGuardsAudit.lean.txt`、さらに `ConnectionProgress` から `CenteredOverlapAudit.lean.txt`、`CenteredOverlapReceiptAudit.lean.txt` を同じ場所に置き、末尾の `.txt` を外す。このフォルダの `CenteredPlanBridgeAudit.lean.txt` も同様に置く。
4. `python reproduce_centered_receipts_checked.py REPO HERE` で `CenteredRawNum00`〜`24` と集約を作る。集約は公開 `CenteredRawArithmeticFinal.lean.txt` と一致する。数値探索を信頼せずLeanで検査する。
5. 他の大きい Lean ジョブと同時に走らせず、`bash HERE/replay-portable.sh REPO EMPTY-OBJECT-DIR` で一つずつ検証する。

この端点は Hall や positive、または他の二パケット形式を一般に証明しない。輸送サイズの測定は `CENTERED-TRANSPORT.log` を参照。
