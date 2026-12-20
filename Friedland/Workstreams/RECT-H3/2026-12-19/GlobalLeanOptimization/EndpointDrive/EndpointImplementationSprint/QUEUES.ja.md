# キュー再開順
- 先行の1,907数値時点区間は ImplementationFirstFullQueues (824442881f239a6c791c4c2c2d520593e6fecf94)。既存SHAとnumeric/semantic workerを使用する。更新 emit_semantic_join.py は実残差のテープ接続の修正で、合格済み入力は再生成しない。
- CENTERED: 幅103のtail K。replay-width103-rest.sh は既存Kを飛ばし、残る形式の後に集約を型検査する。追加の四幅は別のreplay-small-widths.sh。
- 第三ギャップ: 既存archive closeの直後に watch-geometry-next.sh。実定理101、型接続を実定理へ適用、固定4例、被覆統合の順。
- BAND: replay-new-only.sh は数学層と20入力バッチを同じ資源上限で順に走らせる。scope受理は実証明書検査ではない。完全検査定理には BAND-IMPLEMENTATION.ja.md の実入力が残る。
- Lean 4.33.1、既存のメモリ床と共有lockを保持。古いoleanや途中の出力だけを合格にしない。
