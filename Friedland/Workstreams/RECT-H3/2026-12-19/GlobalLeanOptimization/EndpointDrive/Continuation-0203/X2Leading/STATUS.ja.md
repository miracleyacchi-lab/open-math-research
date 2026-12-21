# 第24版 X.2 先頭列 §8.38（02:03継続）

- 既合格の有限 vector Rado、物理未使用ラベルによる第三自由列、BAND/D8 は変更・再検証しない。
- 原式 (69) の短枝 (P\le l^*\), (K\ge n) を対象とし、独立な射影後第三標点と基本零和係数に必要な次元だけを使う。長枝の式(71)や、§8.49–8.51の全受信先同時配置はこの証明の主張でない。モデル・論文の幾何と仮定残りは ACTUAL-SHORT.ja.md に区別。
- 受理済み・未受理は ACCEPTANCE.tsv により区別。厳格 Lean と leanchecker の対が揃ったモジュールだけ hash 付き accepted とする。数値 rank は根の公式除外に使っていない。

重要な新規受理:
- `mass_shear_pair_independent_0203`: 同じ通常列に沿った差商列シアーの独立性。strict 1.823s / K 3.006s、標準3公理。
- `primary_difference_eq_free_shear_0203` と `short_weighted_sum_shear_0203`: 原差商の文字通りの v=s 特殊化。基本の対角だけを引き、補助ラベルは対角0。strict 2.235s / K 2.940s、標準3公理。
- 全枝公式除外や新規GridSpanはなし。短枝の同一点での原(77)、全受信先の開条件、第三商・補完、本来のη/θ/δおよび元行列の全体復元は別に残る。§8.39以降の長枝は未処理。
- `leading_short_bank_witness_0203`: 同一の第二線形写像Yを実際に構成し、射影後第三因子が一次独立で K≥n の短枝において全通常・差商列のテンソル独立性を返す。行読戻しと第三ストライプを分離して厳格 2.407s / K 2.952s、標準3公理。分離前の決定的whnf失敗 19.762s を保存。
- `literal_short_leading_projected_rank_0203`: 固定の元傾き・節点ラベル・zを保ち、LiteralDonor0134を構成。実ordinary0134 + primaryDifference0134を、同一の `TensorProduct.map id third ∘ actualReceiverEquiv0134.symm` に通した像の独立性。strict 2.704s (2,432,472 KiB) / K 3.121s (2,099,704 KiB)、標準3公理。
- `literal_short_core_rank_0203`: さらに同じthirdが消す副配送stripeの独立性を入力し、実(78)の二族の張る空間の次元をラベル数で返す。rootが検証した `actual_core_78_rank_of_third_projection_0203` を直接消費。strict 2.007s (2,416,844 KiB) / K 2.925s (2,098,924 KiB)、標準3公理。この主張は全Wを残した短いbankであり、実供与者追加点のW′制限、(77)の同一点成立、全受信先・全領域は未完。
- `X2OntoRefinement0203.lean` と `X2OntoShortWitness0203.lean` は後続の等次元実枠への接続案のソースのみ。今回未検証で合格に含めない。
