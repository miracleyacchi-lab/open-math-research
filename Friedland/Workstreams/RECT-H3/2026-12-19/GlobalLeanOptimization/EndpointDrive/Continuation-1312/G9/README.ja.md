# G9: 実 rank サイズのピボットとプロジェクティブ座標

actual_rank_pivot_reconstruct は元の列群から rank サイズの可逆な
ピボット A を取ったとき、元行列が B A⁻¹ C に厳密に等しいことを
示す。B と C は元行列の列・行をそのまま読み戻し、ラベルの置換を
仮定しない。逆は Mathlib の Matrix.inv_def（行列式と余因子）。

projective_rank_pivot_normalize はピボットの指定非零成分で行列を
割り、その成分が1になり、rank とピボットの非零行列式が保たれ、
同じ再構成等式が使えることを示す。
normalized_pivot_coordinates_separate は、指定成分を除いた選択行と、
選択行の外だけの選択列が正規化後の行列を一意に定めることを示す。
actual_block_incidence_smul_iff は前回の元 donor ファイバー制約を
同じ原ラベルで非零スカラー倍しても変化しないことを示す。

分母非零の有理チャートで G7 の条件付き順位遷移と G8 の
全供与ブロックを同時に被覆すること、射影次元の不等式による
真の非消滅、元接空間への同一点輸送は別義務。新規の無条件
GridSpan・公式除外は主張しない。

actual_rank_pivot_exists は列空間の基底を成す元列を取り、その部分行列の
行空間の基底を成す元行を取って、全 rank の行列に可逆な rank サイズ
ピボットが必ず存在することを保証する。
normalized_pivot_parameter_count は上の座標添字集合と
Fin (r * (A+B-r)-1) の同値の存在を証明する（指定成分1個を除く）。

| Module | Strict 秒 / KiB | 独立 秒 / KiB |
|---|---:|---:|
| RankPivot | 2.710 / 2,405,840 | 3.007 / 2,086,672 |
| PivotCover | 2.730 / 2,402,436 | 3.509 / 2,086,888 |
| ProjectivePivot | 2.701 / 2,401,948 | 3.032 / 2,086,380 |
| PivotCoordinates | 2.406 / 2,402,960 | 3.078 / 2,086,400 |
| PivotParameterCount | 2.326 / 1,677,412 | 2.765 / 1,422,364 |
| NormalizeIncidence | 3.118 / 2,288,168 | 3.114 / 1,975,288 |

全て標準3公理の範囲。Lean 4.33.1、-j1 -M3350、warningAsError、
独立 leanchecker -v の結果は個別 accepted を参照。

actual_projective_pivot_cover は正 rank の任意の行列について、
可逆な rank サイズピボットを元ラベルから選び、その中の非零成分を
指定して正規化・再構成まで与える（Strict 2.927秒 / 2,408,144 KiB、
独立3.347秒 / 2,086,416 KiB）。
normalized_mem_pivot_rational_image は実際に r(A+B−r)−1 スロットから
三つのスライスを読み、正規化された元行列を再構成する。
Strict 2.699秒 / 2,405,988 KiB、独立3.032秒 / 2,086,276 KiB。
これらも標準3公理のみ。全8モジュール受理。
