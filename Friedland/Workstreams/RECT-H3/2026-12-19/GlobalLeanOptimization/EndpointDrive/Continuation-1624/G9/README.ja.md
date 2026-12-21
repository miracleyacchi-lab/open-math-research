# 一般G9へのG7選択中心の一段チャート

原資料: 7487cd23cd5cc3c6a92f77f9b2be95b98531665f の
`Friedland/Workstreams/RECT-H3/2026-12-15/parity-free-star-routing/PROOF.md` §1。
1445の元donor座標と残余階数、1522の実donor選択中心遷移、1552の可変分母・射影回避を変更しない。

`g7_actual_step_chart_cover` は、既に正規化された残余同次元座標の注入的評価 F と
実際の対 x,y (F x y=0) から、両方零、左のみ、右のみ、両側非零の
一段の有限チャートを選び、その同じ順序付き対を復元する。両側非零なら
左ベクトルを変更せず、実係数 g7LinearCoeffs (F x) i の非零ピボットを選ぶ。
チャートの順位増分は x,y の非零性に一致する。
`g7_step_chart_total_slots` は既存の左右持ち上げの自由座標を含め、
p+q、p+q+k、p+q+k、p+q+2k−1 を数える。

この一段の結果だけでは、可変の旧中心基底・旧分母を含む実G7の全順序付き
経路の有限有理チャート化は成立しない。旧中心の左右pivotと先頭のrank行列
pivotを各段で再使用し、元の標点と座標変換の読戻しを保って合成する必要がある。
またG8の比例下界をその経路の合計自由度に供給し、G2の同じ受信点における
二軸実配置から元の接写像の全射性を示す作業が残る。
無条件GridSpan・最新公式根での除外なし。既合格端点の再検証なし。

実物理チャートへつなぐ具体的な残作業：実rank-r基準座標で以前の左・右中心から
独立な列 U,V を元のラベルから選ぶ。例えば左の代表には V の消滅条件と
U の r_U 行ピボット座標が零という条件を積む。積んだ線型条件は p+q 本独立：
線型関係を U の各列で評価すると、V は U を消す一方、
ピボット行列の可逆性でピボット側係数がすべて零になり、残りは V の独立性による。
右は対称。したがって両側とも自由座標 k=r−p−q を持つ。
この右・左の小行列から同じ rank chart を選び、既合格の
`donor_literal_residual_rank` と突き合わせて残余評価の単射性を供給する。
元の各因子は消去した U,V の座標を元通り加えて復元し、元の radical の
自由座標も復元時に残す。残余の双方非零枝でのみ、非零係数を可変分母に
掛け、1552の局所化を使用する。全過程の分母を積にすることと、元ラベルを
保存した全経路の有限被覆はまだ Lean 化していない。

検証済み: `ThirdG7DonorStepCover1624.accepted`。Strict 2.622秒・
2,026,876 KiB、独立K 3.122秒・1,729,736 KiB。
公理は propext、Classical.choice、Quot.sound のみ。

残余評価の注入性の短い接続：左の零ピボット代表 x が右側の零ピボット代表を
すべて消すとする。任意の右消滅空間のベクトルは既存の
`actualCentreLiftChart` で右代表と旧右中心の線型結合へ分解できる。
後者も x が消すので `g7_before_left_ker` から x は旧左中心の張る空間に属する。
左旧中心のピボット小行列が可逆で x の対応座標が零だから x=0。右も対称。
この接続を実フレーム上で証明して初めて、一段の全被覆の仮定
`Function.Injective F` が実際のG7から供給される。

検証済み: `ThirdG7StackedCentre1624.accepted`。旧中心と元の消滅条件
を扱う `g7_literal_stacked_surjective`：可逆な `U.submatrix r id`、
`M * U = 0`、`Function.Surjective M.mulVec` の下で
`Function.Surjective (fun x : I → K => (x ∘ r, M *ᵥ x))`。
`g7_literal_stacked_kernel_finrank` は同じ仮定で
`finrank K (g7LiteralStacked M r).ker =
 Fintype.card I - Fintype.card P - Fintype.card Q`。
したがって上記の stacked 条件の次元計算は Lean 済み。
Strict 3.254秒・2,407,244 KiB、独立K 3.438秒・2,086,824 KiB。
許容3公理のみ。実 donor すべてへの連続読戻しは未証明。
