# 1552 Higher followup（原 marked embedding と固定ゲージ）

- higher_actual_marked_spare_scalar_join1600 R1 K：1522/1552の実 load/slot consumer を使い、`m ↦ inr (inl m)` と原の因子 `(Pi.single (mark m) 1, (0,my m))` に対応する純積核基底の項を明示した。完全基底の純積性も保持。Strict 3.397秒 / 2,780,488 KiB、K 4.276秒 / 2,430,572 KiB、標準3公理。
- 原ロスター（Fin r）への輸送と実テンソル核の標準射影の統合は別検査。基底添字に対し span だけを読み、印の選択を置き換えない。
- 固定水平ゲージの多項式置換は、選択点における真の同一像条件の物理証人で一度だけゲージ係数を選ぶ。横セルのみ固定係数で混合し、スカラーと共有セルは変数を同一に保持。非零観測は同じアンカー値と文字通りのスカラー値で示す。

目標GS/Formula4は未合成。必要なのはなお同一物理コアにおけるゲージ付き保持値と元の raw tangent フレームの同一性、および既合格のスカラー三スロット提案による非零条件の実現をまとめて最大normal chartへ渡すこと。公式除外なし。Sealed済み1552 archiveとは別に保存。

higher_actual_marked_tensor_roster1600 R2 K。実joined kernelの元添字から rank-nullity の r を使って Fin r へ読み戻し、元mark埋込を真の因子そのままで保ち、同じ Φ の核が exact span であることを証明。既合格 paired tensor 同型を使用。Strict 3.012秒 / 2,782,780 KiB、K 4.179秒 / 2,432,372 KiB、標準3公理。R1 型展開失敗の診断を分離。

higher_fixed_gauge_retained_pullback1600 R5 K。原物理コア多項式表 P の同一アンカー c0 で注入的な実水平行と選択保持行が同じ像を持つなら、その像等式から **可逆** ℂ 線型ゲージを構成して固定する。横系列のみ同ゲージの列で置換し、標準scalar/cross座標を一切混同しない。Core⊕Scalarの多項式Rを明示し、同じ c0 と選んだ保持スカラー値 s0 で評価が Q(T) に一致して非零。Strict 2.762秒 / 2,426,772KiB、K 4.187秒 / 2,100,320KiB、許容3公理。

次の exact obligations：元P0の二変更標的の係数を polynomial table P に実装し、同一選択保持値の injectivity/range equality を供給する。上の R のアンカー実現を anchored fibre に渡す。スカラー source 銀行の元ラベルでこの R の非零値を slot hit へ渡し、真の C/paired Tensor/marked roster の同一性を読む。raw 側の marked frame の同一性と native rank guards との積が合格するまでは Formula4 / GridSpan は未達。今回の検査は Formula4 を直接 unconditionally invoke できるようにはしていない。

higher_actual_scalar_atom_witness1600 R1 K。保持スカラー値を原銀行の厳密な座標（vertical other i,h / crossed mark h1,h2）へ単射に戻し、対角 mark h,h を元の値0のまま保つ。保持テストをrenameしても同じ非零評価。これが scalar witness の hmark/hp の座標入力。Strict 2.229秒 / 2,418,988KiB、K 3.889秒 / 2,099,872KiB、許容3公理。4件ステージ済み、全ガード終了。
