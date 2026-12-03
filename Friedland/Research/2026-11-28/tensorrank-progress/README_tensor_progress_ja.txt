Erdos? no — tensor rank problem Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2
2026-11-28: independent auxiliary work (no claim of full solution).

Python検算済みの結果
(1) 7×9×9 の接空間行列 567×625 (mod 2): 567本の右逆行列条件をすべて検査した。
(2) 7×2×2 の交差ブロック行列 28×28 (mod 2): 28本の右逆行列条件をすべて検査した。
(3) 7×28 の境界ブロック行列 812×829 (mod 3): A B = I_812 を検査した。

数学的帰結（条件付き）
7×m×m, m=2k, k>=14 における期待階数は 7k-8。
既存の SixSliceTensor.grow 型のブロック補題を7次元に適用するには、
  Spans(7,28,28,90), Border(7,28,2,90,7), Cross(7,2,7)
の3条件が必要。現状、CrossとBorderの数値証明書は得られているが、
基点 Spans(7,28,28,90) の証明書も、全体を接続するLeanの型検査も未完成。
特に 7×9×9、Cross、算術補題に対応するLeanコードはまだカーネル未検証。

検算用コマンド
  python3 -I -X utf8 verify_tensor_7_9.py
  python3 -I -X utf8 verify_tensor_cross.py
  python3 -I -X utf8 verify_border_npz.py  # numpyが必要

Leanファイルの確認（.oma/formal-conjecturesから）
  lake env lean TensorSevenCross.lean
  lake env lean TensorSevenEvenRank.lean
  lake env lean Tensor_7_9_standalone.lean
Tensor_7_9_standalone.lean は既存の親還元
  OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1
を import するため、当該モジュールを先にビルドする必要がある。

関連ソース
  https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/0805.3777/TensorRank.lean
