# SIX_ONE固定後の実証明・検証記録（2026-12-20）

- SIX_ONEの無条件定理と公式残存領域からの除外は `5feaa6e76c04f3506ff0f1e82432da2069c9ac7b` の合格成果を使用。再検証・再実装なし。第4版・統合稿に変更なし。公式提出なし。
- 第三ギャップ：G9等号の (13,90,104;594) と (13,91,105;601) は元の third_gap.py の割当を `ThirdGridReceiptBridgeNext` から既存実幾何に接続。両方の無条件 GridSpan、387・matching・Pencil・Spare のいずれにも含まれないこと、両方を除外した公式端点同値 `official_after_spare_six_one_and_g9_pure_ends` が厳格Lean・独立カーネル・公理監査合格。公式H3自体の無条件証明ではない。二つの入力割当と元ログを保存。公式統合の記録には直前の SIX_ONE 用再生スクリプトのハッシュが残るため、今回の正しい再生スクリプトを recipes に別保存。
- Archive：`ThirdUnified109` の実供給は `ThirdSupplementReuse108`／`ThirdWingJoin108`、および旧 Archive とは別に必要。元の `Archive.outside` の供給元は `PairComplete36` (80915e624f00521a4e40de98fcc6fb5daf766ed3) と `Early45Terminal` (8b931abcffc1dfc50d8f1f73e5609bb3619c1e0b)。同じ範囲だと扱わない。短軸3本は c≤L 限定、第三ギャップ c=L+3 に使えない。a≥7 の第三ギャップで E>L+6 も厳格検証。したがって旧 outside は a≥9 の残存枝を閉じない。一般G9・Archiveの実配置／全域被覆は未合格。
- SHARED_SPINE：`literal_contact_dimension_identity`（同じ z,J,T の投影核は正確に ker(T)⊗S）、`common_radical_of_same_family_jet`（同じTと一次jetから共通根基を読戻す）、`radial_zero_lift_equiv`（独立な半径方向への補正が存在かつ一意）の3本が厳格Lean・独立カーネル・標準公理確認済み。実配置での一定階数の弧からのjet、真の零持上げが全てJに属すること、C₀⊗Sの包含、同じ実投影族でのSchubert条件は未供給。式(4)と無条件領域定理はまだ得ていない。
- G29：元の先頭64行そのものは保存済み証跡で固定。メモリ上限で単独復元不可のため同じ述語を16行×4に分割した別経路で依存objectを復元。左バンク全行の統合と実行列由来8モーメント、右バンク最初の64行が厳格Lean・独立検証済み。34/38は維持、38全体のGridSpanは未完成。
- UPPER47：原47記録の全順序対を既存117鍵に写す被覆を12分割し、厳格Lean・独立カーネル合格。階数や共通raw配置の成立を意味しない。
- BAND：初窓の算術は行0–14、物理積は行0–7の局所証跡まで確認。初窓の完全核・136窓・代表端点は未完成。
