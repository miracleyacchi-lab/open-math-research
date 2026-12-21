# 一般G9：G7の実ドナー前置区間のピボット

原証明：固定7487cd23cd5cc3c6a92f77f9b2be95b98531665fの
`Friedland/Workstreams/RECT-H3/2026-12-15/parity-free-star-routing/PROOF.md` §1。
以前合格の選択中心四分岐、r−p−q、同一の実ドナー座標、およびG8射影の
終端を維持。旧端点の検証なし。

* `g7_actual_stacked_pivot`：旧中心 U の指定ピボットが非零で、既に選んだ
  消滅行列 M に対し M U=0 と M の全射性を持つとき、同じ列台帳上の
  stacked 行列に **可逆な別ピボットが存在**し、元の列ラベルの補集合が
  自由座標になる。この別ピボットは仮定でない。
* `g7_original_centre_step_input`：旧中心全部の行列 U,V が V U=0
  なら、その両方の旧中心ピボットと上記の新 stacked ピボットを構成。
  選出V行の消滅条件は旧Vの全条件と同値。選出U列の像は旧Uの像に一致。
* `g7_every_original_prefix_pivot`：元の評価 x·M y の対角と双方向星方程式で
  各 j の `EarlierChosen sel j` を作り、同じ元の順序とラベルを保って
  前置区間の stacked ピボットを供給する。ラベルを独立な別物に置換しない。

主な残義務：可変の旧分母を維持した両側の零ピボット代表の同時読戻し、
そこでの残余評価の非退化性と一段4分岐の実消費、可変ピボットを合成し
経路全体を有限有理チャート化する帰納、G8の自由座標合計の厳密な差、
G2実橋の同一物理標点への輸送。公式出口の
`RectangularH3.ThirdG9.grid_of_g9_literal_star_matrix` には
`Function.Surjective ((g9LiteralStarMatrix x y base extra order picks).map
(eval (fun _ => 0))).mulVec` の実入力がまだ必要。
これは新規無条件GridSpan・公式除外ではない。

受理済み：StackedPivot Strict 3.238秒 / peak 2,409,624 KiB・
独立 3.738秒 / 2,087,468 KiB。OriginalStepInput Strict 3.498秒 /
2,418,808 KiB・独立 3.323秒 / 2,087,896 KiB。
両moduleの監査は propext、Classical.choice、Quot.sound のみ。
EveryPrefix 受理済み：Strict 3.495秒 / 2,409,416 KiB、独立
3.485秒 / 2,089,328 KiB、同じ許容3公理のみ。
