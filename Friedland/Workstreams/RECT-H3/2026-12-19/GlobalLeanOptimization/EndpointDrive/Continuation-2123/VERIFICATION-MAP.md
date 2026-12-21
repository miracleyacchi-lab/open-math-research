# 21:23の受理・再開記録
- `ACCEPTANCE.tsv`：今回新たに両相終了0で、22秒/17秒上限を守り、ソース・olean・原ログのSHAが照合された証拠。別のカットを同じ証明として数えない。
- `REUSED.tsv` と `Audit/P21-REUSED-RECEIPT.sha256`：既受理の読み替えではなく、元の証拠。再実行しない。
- 受理判定は `audit-checkpoint.py`、段階確定時の封印は `seal-checkpoint.sh`。strict と independent は別の原ログ。guardの待機・保持は別記、並列イベント時間の和は経過時間として使わない。
- 大型のアーカイブは GitHub の場合 `.part00`, `.part01`, … に分割されている。昇順にバイト連結して `ARCHIVE-SHA256SUMS` のファイル名に復元し、SHA-256 を照合してから展開する。
- 生成のみ、タイムアウト、OOM、未実施の相は受理表に入れない。条件付き定理の受理は無条件のGridSpan／公式切断とは別。
- 出発点の公式根は Audit/RESIDUAL-MAP.ja.md、論文の実適用・非適用は Audit/V17-DEPENDENCIES.ja.md。
