# G29 P28: 同一受信先の逆巡回構成
凍結：P28 / 旧テープ1192まで両相合格、1224は生成のみ。旧テープ実行は行っていない。
前回の配分 all_donors_checked / all_receivers_checked、AllocationFacts、NativeLabels、および Cyclic の原差商・η分母払いは再検証していない。

## 供給済み部品と未供給の区別
実際の合格は ACCEPTANCE.tsv のみ。証明の強さは個別モジュールの型を参照。
- Extend/CoordinateChart/ActualDonor: 単一のドナーイメージ変数上、全受信座標の占有独立性を同時に要求でき、同じ実列を変化させる間に隣接商 F が不変。
- Augment: 同じ変数上で、前段独立性だけでなく次段用PgY全射と、指定して固定した核座標列のPgYによる分離を同時に要求できる。
- Reverse: g−1,…,g+1 の同一既選択値を次段へ渡す有限帰納（隣接添字の整合と、最後の g を選び直さないこと）。これ単独は物理供給ではない。
- FullSparkChart: 任意のk選択列の非零小行列を共通行列変数で一括供給。NextQuotient は固定 Y_next の真の商にこれを持ち上げる。両相受理済み。
- RosterUse/Placement: 既受理の60組から原ラベルの予約と実補完候補を取り出す。filler_uses_original は受信先 g、prev(g) および予約を排除する。filled_coordinate_budget は全配分受付から各座標の厳密K列を抽出する。Place0 の一括反射は strict 18.718秒合格・独立17秒上限で停止、未受理。高速経路は同じ元ロスターから生成した実ラベルのみ（異なる補完選択は許容）を用い、順序・重複・除外・欠損数を Lean で別途照合する。LiteralFill0～24 は個別 receipt 無しなら生成のみ。
- CoordinateSurj: 各座標のK本が本当に線形独立なら、割当てられた原純積を座標ごとに結合した物理商の射影行列が全射。別々の原Yを結合する定理ではない。

## 最終的にまだ必要な型
受信先 g ごとの**実配置**として、（a）固定群 Y_g と先行 Y_prev、同じQ_gの原608個のZ標点、原ロスターに属する予約・補完列、（b）凍結Y_nextに対する隣接商の実核基底とその各 group\{u} への制限独立性、（c）逆巡回で各 donor の実kernel係数列・費用を現在の全座標占有へ埋める、の三つを同じ資料から構成する。その後に `placed_products_surj` を消費し、原物理商の行列と一致を証明して、各 g の raw 非零小行列を供給。
各 g の個別証人は違ってよいが、最終の guard は唯一の原 raw Y/Z パラメータ環上に載せる。原接行列の頭部供給および既合格η特殊化消費は lane 2/root の成果と合流する。このディレクトリ単独には完成した hLocal・GridSpan 25 47 75 608・公式cut は無い。

最終消費の具体名は `../Cyclic/CyclicGridFromNativeHead2320.lean` の `grid_G29_of_native_head_and_tail2320`。特に未供給の局所素材は、実マーカー `seed` と同一 `index : RawYZ2320 → σ` 上で、`hTail : Function.Surjective ((g29NativeQuotient2320 (seed ∘ index)).comp (M.map (eval seed)).mulVecLin)` を全受信先から実合成する部分。各 M 列の原差商評価は `compensated_tail_seed_receiver2320` の同一 group/off-group 比較に合わせる。補完列は元のラベルの純積（追加の点ではない）とし、元の接列由来であることが必要。

受理追記：`native_kernel_budget` は m−k 本のリテラル行列について単射性と kernel 全射の両向きに合格。`choose_actual_donor_with_propagation` はその核復元を入口に、同じ adjusted donor の単射、次 donor 工程用 PgY′ 全射、全占有座標の独立性を同時結論する。受信先0の `filler_literal_ok_0` は 2.913秒 strict、3.655秒独立で受理。受信先1～24は生成のみ、再開時には FastPlacement を再検証せず個別証明を消費する。
