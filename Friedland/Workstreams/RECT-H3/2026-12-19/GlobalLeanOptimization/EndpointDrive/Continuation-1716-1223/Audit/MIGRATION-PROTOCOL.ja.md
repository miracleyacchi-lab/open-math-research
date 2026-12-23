# 安全移行プロトコル（2026-12-23 17:16 JST 開始）
基準 3a4d84c75f8e945eac5ae8aceb9b815e18592399。研究ブランチのみ。
旧Dot・旧チャットを削除しない。新チャットを自動作成しない。
公式H3は未完。P50の113cutを固定。今回の数学的局所/領域受理と復元作業、旧受理、公式cutを別記する。
V24はユーザーが保有する元PDF Friedland-V24(1).pdf、元ソース Friedland-V24-Source(1).zip を2026-12-23 17:19 JSTに再取得して旧SHA一致。個人Libraryの元ファイルをそのまま再利用し、公開リポジトリへ重複添付しない。ハッシュはAudit/V24-SOURCE-PINS。
P50の原source、object、binary import graphは基準の祖先 Continuation-1140-1223/OfficialReplay/FiveM18/EXACT-CLOSURE-P50-1140.* に保存。全研究objectがこの小アーカイブに入っているわけではない。restore_exact.py は復元対象の厳密SHAとmember locatorから隔離ディレクトリに取得する。他の同名oleanで置換しない。
標準: Lean4.33.1、Mathlib固定SHA、全package pinとcache-targetsはOperations。元standard scriptは基準Continuation-1630-1223/Operations/restore-standard-1630.sh。取得後、ACTUAL-FINAL-CLOSURE.tsv, ACTUAL-FINAL-COMPANIONS.tsv の全標準SHAを照合。旧centralのUnionのSHA不一致はP50標準一致と別事実。
新規検証は -j1 -M3350 -DwarningAsError=true、strict/audit22s、K17s、MemAvailable4450000KiB、単一lock、標準3公理。既受理証明を再計算しない。独立入力集合とfirst-provider hashを照合してからguarded_verify.sh。CI課金・権限変更なし。
