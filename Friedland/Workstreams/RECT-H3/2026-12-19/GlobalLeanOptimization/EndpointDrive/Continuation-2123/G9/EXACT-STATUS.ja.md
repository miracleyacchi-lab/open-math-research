# 受理範囲（全宣言は RectangularH3.ThirdG9）

- `ThirdG7PairedAtFixedSlot2018.lean`, `g7_paired_at_fixed_slot`:
  元の固定正則pivot・左残余 (x)・右補集合ラベル (j) を入力とする。
  同一の実行列における (j) の対角係数が非零、実右残余 (y)
  が同じstackの核にあり (xcdot y=0) のとき、元の右補集合の
  (j) 以外の座標だけを追加した実パラメータで (y) 全体を復元する。
  左因子を含む旧局所化環の任意の値は一つの環写像で保持する。
  存在する枝の分母・有理係数は実特化の前に固定。
- `ThirdG7LiteralStackReadback2123.lean`:
  `g7_left_prefix_stack_readback` と `g7_right_prefix_stack_readback`
  はコードで選んだ実元行列への**全成分等号**。
  `g7_literal_frame_units` は元の4テストから両stacked小行列式を
  同じ局所化で可逆化し、`g7_right_prefix_rank_from_tape` は
  保存した実pivotの非消滅から右stackの
  `rank = Fintype.card (Fin (q+p))` および実小行列式非零。
- `ThirdG7SelectLiteralPivot2123.lean`, `g7_select_original_pivot_code`:
  同じ (N,X,Y) における実star・diagonal入力から
  `G7OriginalPivotCodes P (EarlierChosen sel j)` を選ぶ。
  左右ランク値は元prefix rankに一致し、4値は同一の `g7PathEval d z hd`
  下で非零。数値標点は有限コードに含まない。
- `ThirdG7OriginalSelectedAxes2123.lean`:
  `g7_original_prefix_frames_readback` は左右の物理prefixへの
  成分等号。`g7_fixed_donor_annihilator_inputs` は同じ選択コードの
  元行列・元ラベルから
  `V * U = 0 ∧ V *ᵥ x = 0 ∧ Uᵀ *ᵥ y = 0 ∧ dotProduct x y = 0`。
- `ThirdG7RawPrefixAppend2123.lean`, `g7_raw_path_extend_readback`:
  元 form (N) と全 donor の先行ラベルを一つの実評価に保持して、
  `Fin.last s` だけに新 donor を付加する。
  供給入力は次枝の係数準同型 (g)、その評価互換 `hg`、新 donor
  左右の実読戻し `hx/hy`。これ自体は枝の存在や余次元を仮定なしで
  証明するものではない。

# 次の本体入力

固定右枝を有限族へまとめる `g7_finite_paired_slots` と全4枝の
`g7_four_residual_extensions2018` の進捗は各strict/K受理印を見る。
一般の親チャート C に対して、各離散元ピボットと残余枝を一度選び、
`g7_raw_path_extend_readback` の `hg,hx,hy` を中心・raw補集合の
リフトから供給する必要がある。`g7_finite_literal_donor_layer` 候補は
既存のその読戻しを有限 Sigma 枝に消費するが，条件 `hnext` の実供給
と全ラベル帰納は別義務。G8 の同じラベルの支配的射影を排除し、最後に
実G2全射 `hzero` を元の `g9LiteralStarMatrix` に供給する必要がある。

無条件GridSpan、新規公式除外、固定wing再計算はなし。
