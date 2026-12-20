# 第三ギャップ先頭8形式の最小実幾何チェックポイント

固定 Lean 4.33.1 と元 worktree の lake-manifest に揃える。144ワークスペースソース、凍結時点の110オブジェクト。これらの依存は復元用キャッシュであり、新たな証明合格ではない。先頭8の最終独立カーネル合格は未確認。旧223の統合器は含めない。

このフォルダの part-000 から順に `cat third-first8-cache.tar.zst.part-* > third-first8-cache.tar.zst`、`sha256sum -c ARCHIVE-SHA256.txt`。新規作業領域へ `tar --zstd -xf third-first8-cache.tar.zst`、作業領域ルートからアーカイブ内の `SHA256SUMS` を `sha256sum -c` で検証する。既存稼働中のオブジェクトへ重ねない。

復元は既存の `restore_geom.sh` と `replay-first8.sh` を `lake env` でこの順に実行する。 既存cacheを再編成せず、不足しているモジュールだけを補う。CLOSURE.tsv は先頭8から辿れる実ソースの順序・SHA・凍結時のキャッシュ可否を区別。EXTERNAL.txt は固定Mathlib/Lean依存。最新の停止原因が型エラーと確定した場合は当該ログを保存し、依存不足と区別する。
