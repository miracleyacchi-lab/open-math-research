# G7 同じ中心から選択中心の4分岐への接続

原資料：固定7487cd23cd5cc3c6a92f77f9b2be95b98531665fの
`Friedland/Workstreams/RECT-H3/2026-12-15/parity-free-star-routing/PROOF.md` §1。
1703の全prefixピボットと1624の一段4分岐等は再検証しない。

* `g7_actual_left_representative_zero`：元の左旧中心列 U、元の右消滅
  行 V、左・右の pivot p,q に対し、V U=0。x が V を満たし p 座標が
  零で、Uᵀを満たす q-零の全yを消せば、x=0。実右中心への持ち上げと、
  Uの列空間への二重消滅、元の可逆pピボットを使用。
* `g7ActualStackedLinearChart` は抽象同次元の同型ではなく、元のピボット
  補集合への座標制限を線型化する。成分等式
  `g7_actual_stacked_linear_coord` を持つ。
* `g7_centre_residue_pairing_readback` は元の左右因子を両側の中心で
  割ったときの評価等号。ここで使う x−Ua, y−Vᵀb は保存された物理因子
  と旧中心列そのものから取る。
* `g7_original_representative_step` は上記の零根基を使って
  `g7_actual_step_chart_cover` の `Function.Injective F` を供給し、
  元の残余対の実値と零/非零の増分を返す。
* `g7_original_centre_step_from_pivots` は、上記 consumer に両側の
  補集合座標を渡す。r−p−q 次元は、補集合の基数と実ピボットから供給する。

未完：元の全prefixから選んだ旧中心基底を両側のここで使うものへ接続し、
各段の可変分母と元ラベルの変数順・rank状態を保存した有限有理チャートを
帰納的に合成する必要がある。G8の全体の自由座標差と、G2の同一実配置
への全射の輸送は別義務。無条件GridSpanと公式除外は主張しない。

PhysicalCentreResidue は Strict 3.203秒・2,406,296 KiB、独立
3.731秒・2,086,628 KiB、許容3公理で合格。
ActualLinearChart は Strict 3.531秒・2,410,080 KiB、独立
3.358秒・2,087,336 KiB、許容3公理で合格。
ActualResidualNondegenerate は Strict 3.077秒・2,408,852 KiB、独立
3.521秒・2,088,324 KiB、許容3公理で合格。

全体の消費型の目安（G8の原資料 all-equality-layers/PROOF.md §G8、
§G9 Step C）：零化フォームrank r、実受信先商 A×B、ドナー t ラベルの
パラメータは、フォームの射影ピボット r(A+B−r)−1 に、各ラベルの
radical lift A+B−2r と残余実座標の合計を足したもの。共有橋を二重加算
してはならず、G2の片側rank2根基での費用は3、4ではない。
全経路の具体的有限有理チャートをこの実数え上げに組み上げ、その次元が
受信先変数の次元より厳密に小さいことを証明してから、1552の既存射影回避へ
接続する。最終の既存consumerは
`RectangularH3.ThirdG9.grid_of_g9_literal_star_matrix` の
`hzero : Function.Surjective ((g9LiteralStarMatrix x y base extra order picks).map
(eval (fun _ => 0))).mulVec`。同一物理配置における全 hzero は未供給。
LiteralStep は Strict 4.820秒・2,417,884 KiB、独立
3.311秒・2,089,112 KiB、許容3公理で合格。
ActualPivotConsumers の入力は元左右旧中心の可逆ピボット、V U=0、
現在の元二因子の左右消滅条件・元評価の零化であり、両側の残余可逆
ピボット、座標線型同型、残余評価の注入性を仮定しない。両側のrank
r−p−qを供給して同じ実因子の一段のチャートを返す。
ActualPivotConsumers は Strict 3.219秒・2,424,160 KiB、独立
3.416秒・2,093,364 KiB、許容3公理で合格。
