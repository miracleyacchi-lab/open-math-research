# G7：元の全prefixと有限有理経路の接続

原資料：固定7487cd23cd5cc3c6a92f77f9b2be95b98531665fの
`Friedland/Workstreams/RECT-H3/2026-12-15/parity-free-star-routing/PROOF.md` §1。
先行のG7実4分岐（1732）、全prefixピボット（1703）、G8射影回避（1552）
を再検証せず参照する。

* `g7_original_prefix_step` は実配置の元の対角・双方向星から、
  任意の元ラベル j の切断における実旧中心2基底、現在の双方の消滅、
  現在の実評価零化を供給し、同じ座標の既存4分岐を消費する。
  利用可能な実ラベルが m 個なら branch 座標は
  `Fin (m - card (Fin (rank L)) - card (Fin (rank R)))` 上。
  これは (m-operatorname{rank}L-operatorname{rank}R) と同じだが、
  既存消費型との従属添字合わせのため Fin の基数を表示する。
* `g7_original_donor_raw_readback` は元rank-pivotの残余因子から、
  左右の元のradical liftを復元する。元のピボット補集合以外の
  自由座標は増えない。厳格2.870秒・2,406,216 KiB、独立3.229秒・
  2,086,488 KiB。許容3公理。
* `g7_path_common_open` は同じ元の基点 t において非零のすべての
  次pivotを一つの累積分母 d*a に可逆化。新しい自由座標は不要。
  厳格3.158秒・2,082,788 KiB、独立3.049秒・1,780,936 KiB。許容3公理。
* `g7_path_eval_extend`（累積分母更新の前後で元のtの値を保持）、
  `g7_rational_prefix_lift_readback`（中心pivotの逆積と実係数評価が
  可換）、`g7_append_path_specialization` と
  `g7_append_new_slot_value`（旧座標を保って新自由変数を末尾に追加）、
  `g7_rational_diagonal_readback`（有理係数の実対角ピボットの読戻し）、
  `g7_actual_prefix_span_step`（元の切断ラベルにおける選択／非選択
  のrank増分）は、追加の経路部品。受理状態は末尾の検証欄で区別する。

## 最終配置までの未完部分

各有限チャート符号で元のドナー順・rank状態・実左右ピボット・
実残余ピボットを固定し、有限帰納で **全** 元の配置を、累積分母が
その配置で非零の有理パラメータ経路へ入れる定理がなお必要。
eligible familyの補集合条件をパラメータ全域に課す必要はなく、
各実配置が対応するどれか一つのチャートの評価に一致すれば、
既存の1552射影回避で使用可能。分母は元配置において厳密に非零にする。

G8では rank-r 作用の射影変数数 r(A+B−r)−1 と各元ドナーの
radical lift A+B−2r、G7経路の実自由座標の合計を加え、原§G8・G9
Step Cの比例下界と共有橋の修正分から、真により小さい自由次元を
供給する。G2の同じ元配置への実橋の全射輸送は未供給。
既存の公式出口 `RectangularH3.ThirdG9.grid_of_g9_literal_star_matrix`
の未供給仮定：
`hzero : Function.Surjective ((g9LiteralStarMatrix x y base extra order picks).map
(eval (fun _ => 0))).mulVec`。
無条件GridSpan・公式除外なし。歴史的387やwingを再走していない。

## 検証欄
PrefixStepPath は Strict 4.161秒・2,429,272 KiB、独立
3.788秒・2,093,096 KiB、許容3公理で合格。
RationalCentreTransport は Strict 3.300秒・2,410,164 KiB、独立
3.485秒・2,090,740 KiB、許容3公理で合格。
ActualPrefixRoster は Strict 3.156秒・2,413,528 KiB、独立
3.509秒・2,087,308 KiB、許容3公理以内で合格。
RationalDiagonal は Strict 2.523秒・2,083,768 KiB、独立
3.044秒・1,784,816 KiB、許容3公理で合格。

未供給の経路仮定の細目：選択中心の双方非零の分岐では、実残余左
ベクトルの非零評価係数を選ぶ（1624のcoverの最後の結論）。
その係数と旧中心左右・stacked左右の小行列を同一の次pivotリストに
載せる。非選択中心ではrankを更新せず、k>0なら残余対の自由度は
2k−1 以下、k=0なら 0。各ラベルの旧中心lift p+q と
元radical slotsを重複なく追加できることを、有限分岐の全符号に対し
同じ物理方程式へ読戻す必要がある。今回の点ごとの実ステップは
この全有理チャート被覆そのものではない。
AppendSlots は Strict 2.973秒・2,081,300 KiB、独立
3.478秒・1,783,596 KiB、許容3公理で合格。

最終の経路消費：
`g7_original_rank_path_sum` は 0≤k≤n の元prefixの階数を、元の
先行中心に従属しない選択ラベルの増分の有限和に帰納的に等置する。
`g7_terminal_rank_path_sum` は n で元の全選択ラベルのspanに読戻す。
`g7_append_path_and_accept_pivots` は1段の有理経路を、正確に新自由
座標だけ末尾に追加し、同じ元の評価点を失わずに次の実pivotを1分母で
可逆化する。任意の旧有理要素と、新座標変数の両方の読戻しを返す。
この定理への次pivot列は、その実ステップに使う決定したピボットを
前の実物理データから組み立てる必要がある。
ComposePath は Strict 3.247秒・2,420,276 KiB、独立
3.686秒・2,097,224 KiB、許容3公理で合格。
RankPath は Strict 2.634秒・2,406,348 KiB、独立
3.547秒・2,087,484 KiB、許容3公理で合格。
