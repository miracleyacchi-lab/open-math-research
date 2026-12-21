# G7: 点に依存しない有理チャートの初期化・延長

原資料：7487cd23cd5cc3c6a92f77f9b2be95b98531665f の
`Friedland/Workstreams/RECT-H3/2026-12-15/parity-free-star-routing/PROOF.md` §1、
および all-equality-layers/PROOF.md §G8・Step C。既受理387、Wing、
1732–1828の実前置区間を再走しない。

- `g7_fixed_path_open`：恒等式の係数が固定された任意の有限pivot tape
  に対し、**基点より先に**一つの共通分母 a を選ぶ。全ての t で、
  旧 d と各実pivotが非零なら新 d*a もその t で非零になる。
  点ごとに異なる有理関数を選べる従来の量化を強め、固定有限族に必要な
  量化を供給する。
- `g7_fixed_path_append`：同じ量化で旧変数 m と新自由変数 k を
  Fin (m+k) に追加し、旧有理係数・新しい元スロットの値をすべて保つ。
- `g7_fixed_normalized_rank_chart`：固定ピボット符号に対し、
  投影規格化したrank行列を、元の重複しないスロット（規格化成分を
  除く）から固定された有理係数で再構成する。分母も点より先に固定。
- `g7_finite_open_projective_rank_start`：離散ピボット符号
  （両側の元ラベル埋め込み、規格化位置）を有限化し、恒等零分母を
  除いた固定族で各rank k>0の元フォームを覆う。自由変数は
  正確に k(A+B−k)−1。次のrational prefixの入力に必要な実rank
  小行列の可逆性も共通分母に含む。
- `g7_symbolic_paired_right_readback`：左右の実残余ベクトルが
  非零の一段の選択済み枝で、実右stacked chart・対角ピボットを
  消費して、右残余を有限個のオフピボット自由座標から丸ごと復元する。
  抽象商の同型ではなく、実ピボット補集合の列を使用する。

## 正確な未完の最終入力

初期rankチャートの被覆は、全実ラベルの悪い**ドナー配置**の
固定有限族 C の被覆とは違う。初期チャートから物理ラベル順に
1828の左右実stacked minorsと枝固有の対角pivotを固定符号にし、
上記の分母更新を反復。各枝で追加するのは旧中心へのlift p+q、
radical 自由座標および当該残余分岐の座標だけであることを
個々の実同点で読戻し、終端まで有限族で覆う定理が未供給。

`donor_common_avoids_finite_charts` への残る実入力：有限 C,
`m : C → Nat`, `d : ∀ c, MvPolynomial (Fin (m c)) K`,
`f : ∀ c, Fin n → Localization.Away (d c)` と
`hm : ∀ c, m c < n`, `hd : ∀ c, d c ≠ 0` のもとで、
各悪い元配置 p がある c,t,ht の
`(fun i => g7PathEval (d c) t ht (f c i)) = p` となる被覆。
G8の実消費には `hblock : ∀ b, loss b ≤ allowance b` と
`hmargin : (∑ b, allowance b) + bridge ≤ gap` が必要で、
共有橋は同じ元配置上で一度だけ計上する。単純な局所和でこの
全体次元差を結論しない。G2の残余線を消す実橋と全受信先同一点は未供給。
既存最終consumerの不足は
`hzero : Function.Surjective ((g9LiteralStarMatrix x y base extra order picks).map
(eval (fun _ => 0))).mulVec`。無条件GridSpan・公式除外なし。

## 受理
厳格・独立検証は表と *.accepted を参照（許容3公理のみ）。

`g7_all_positive_rank_initial_family` は固定rankの有限初期族を
元の (1leq kleq |I|) の有限型で直和するもの。ここで
`m(c)=k(c)(|I|+|J|-k(c))-1` がチャートごとに変わる。
この初期族と均一な次の分母更新を使う際、次のピボットの上限索引は
元の行列の有限ラベルから選んだ **離散データだけ**に依存させる。
実配置のベクトルの値をチャート符号に組み込んではならない。
最終の任意長経路で必要な二つの実入力は、(1)その固定符号から
全元投影係数を組み立てる有限帰納、(2)同じ符号の自由スロット総数に
対するG8/G2の厳密不等式である。
