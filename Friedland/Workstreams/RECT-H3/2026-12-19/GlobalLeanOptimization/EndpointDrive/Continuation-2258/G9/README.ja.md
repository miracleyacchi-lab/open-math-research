# 22:58 一般G9 — 実donor全ラベルの有限有理被覆

この段階は既受理wing・有限行列の再走を行っていない。
受理対象はファイルごとの `*.accepted`、strict・kernel・guard、
ソース・oleanのハッシュが一致するもののみ。
各Lean宣言は `RectangularH3.ThirdG9` 内。

1. `ThirdG7CentrePairLifts2018.lean`: `g7_centre_pair_append` は
   実際の先行左・右中心分を p+q 個の枠で戻す。元の零ピボット残余、
   元のP/Qの同一基底と同じ係数環を維持する。
2. `ThirdG7FullLiteralDonor2232.lean`:
   `g7_full_literal_donor_from_residues` は同一残余チャートから
   両中心と同じ原raw補集合を復元する実消費。
   最終段の連続枠はソースの型で ((n+(p+q))+(u+v)) 個。
3. `ThirdG7ActualNextRoster2232.lean`:
   `g7_actual_next_raw_roster` は以前の原ラベルをそのまま読み、
   離散元ピボットと全4枝の有限族から、実際の次donor全成分を供給
   する。追加のランク・零性仮定は原物理列の問題のものだけ。
4. `ThirdG7AllOriginalRosters2232.lean`:
   `g7_all_labels_fixed_rank` は任意の固定正ランク r の原行列と
   全s原ラベルについて、符号を離散有限族に固定した有理チャートの
   存在を与える。被覆した元行列は非零 a による a • M、原X/Yは
   一切の並べ替え・再サンプルなし。既証明の階数ピボットを保持し、
   全ラベルの実対角・star条件を消費する本体が受理済み。
5. `ThirdG7FourStrata2258.lean` と `ThirdG7FixedCodeStratum2258.lean`
   は、四枝の符号を実零ピボット残余の零/非零の組と照合する。
   余次元評価は数値の個数一致ではなく、この実際の離散状態から
   適用しなければならない。

ブロック間を含めたG8: 固定 sel の全ラベル証明を別ブロック間へ
そのまま適用すると、実際には無いクロス条件を仮定してしまう。
`ThirdG7MaskedActualNext2258` は選択時だけ現在のdonorブロック外の
旧値を零にする一方、原の旧ラベルを次枝の同一環写像で保持する。
`ThirdG7AllBlockRosters2258` はその適用をラベル全体で行う。
`ThirdG7ActualNextBudget2258` は各枝の旧実ランク p,q、
両残余の零/非零、枠数を陽に公開する強化。各版が受理されたかは
伴う実ログを参照し、ソースのみを正式消去として扱わない。

G8/G2の厳密な未供給入力:
- 同一原mark・同一射影形上で、実に占有される枝の枠総数と
  実donor接続の `hblock : ∀ b, loss b ≤ allowance b`、
  `hmargin : (∑ b, allowance b) + bridge ≤ gap`。共有橋は1回のみ。
  全ラベル被覆の存在そのものから `m c < n` を推論しない。
- その実ファイバーを射影して、G2の実同一接行列
  `hzero : Function.Surjective ((g9LiteralStarMatrix x y base extra order picks).map
  (eval (fun _ => 0))).mulVec` を供給。
新規無条件GridSpan・公式除外は0。

V18 §7.33–35の一宛先経路はG29担当と重複しない。第三ギャップの
数学的補助：t=3かつb≥2aなら均衡所有数の下枠がceil(b/2)。
奇数 b の計算は
2b(a+b+1)−(b+1)(2a+2b−1)=b−2a+1>0。従って
M_(i+1)≥K_g の線形結合ガードはこの枝で自動。これは実群割当てや
共通接行列の階数、ましてV.5のa≥25適用域の拡張ではない。

追記: `ThirdG7AllBlockRosters2258.lean` の
`g7_all_block_labels_fixed_rank` も厳格・独立を通過。形式的な対象は
同じ実rank r の M と原ラベル X,Y の対角、および i<j、sel i、
part i=part j に限った両向きの星条件。任意の部品分割で原ラベル全体を
固定した有限チャート族が被覆する。別ブロックの交差制約は仮定しない。

`ThirdG7ActualNextBudget2258.lean` の
`g7_actual_next_raw_roster_budget2258` と
`ThirdG7MaskedActualBudget2258.lean` の
`g7_actual_next_masked_block_budget2258` は、局所枝で選んだ
原 p,q 左右ランクと原残余の零/非零、元Dataの枠数を同時に供給する。
後者はブロック選択時のマスクの前後で実層が一致する
`g7_original_step_stratum_same_selected` を実消費する。
全域ではこの校正付き枝番号を帰納で持ち回り、初期射影枠
(r(A+B-r)-1) と各実枝の枠数を同じ受信先について加算する必要がある。
枠計算の局所的な「原枠からの減少」とG8でいう基準からの投影
「損失」 `loss b` は同一記号として使わない。

`ThirdG7ActualBranchLoss2258.lean` の `g7_raw_slots_plus_branch_loss`
も厳格・独立合格。原一組の枠 a+b と、実に校正された有限チャート
で増えた枠数との差は、零残余で 2r−p−q、片側だけで r、
両側で p+q+1。両側枝では非空右余剰ピボットがあるので
(r>p+q)、Natの切捨てを隠していない。今後は全ラベルの各実段で
この等式を加え、原行列の射影枠を含む実チャートの枠総数にする。
個々の式だけから厳しいG8余次元や実G2全射性は従わない。
23:11 JST までに全G9ジョブ終了。未受理試行も保存済み。
