# 21:23 一般G9 — 原 donor の同一配置から有限有理チャートへ

既受理の19:20/20:18は再検証せず、元のG7原座標に限る。
合格は `*.accepted` と厳格・独立ログが一致するもののみ。
`ThirdG7PairedAtFixedSlot2018` は、指定する右補集合ピボットだけを
離散コードに入れ、その外側の数値座標だけを新しい自由変数として
付加する。元の左代表と全ての旧有理座標を同じ準同型で保持し、
同じ実 stacked matrix・対角条件を満たす右代表全体を再構成する。
このソースでは診断だけを除去し、厳格Lean・独立Kに合格した
（3.564秒/2,425,472 KiB、3.152秒/2,099,640 KiB、標準3公理）。

活動中の有限族の接続では、固定枝の依存する評価型を短い
`G7PairedSlotResult` へ切り出した。4枝の前に固定したpivot型を
`G7OriginalPivotCodes` とし、旧原行列の実評価から既知の
`g7_actual_paired_path_input` を消費する。左右の stacked pivot と
旧基底は別の幾何データで置かず、両方を同じ旧 (N,X,Y) と
離散コードから構成する。終端の実全射性を意味しない。

真の全経路の未解消部分: 旧原ラベル列に沿って全ての有効な
コードを有限族として前もって作り、実余因子の被覆を帰納し、
各段の中心 (p+q)・元補集合 ((A-r)+(B-r))・残余
(0,d,d,2d-1) の合成を元ラベルのrank状態で評価する。
個々の枠数から射影次元を直接主張しない。
空ドメインのコードは省き、G8の正確な実ブロック損失
`hblock` と共有橋を一度だけ加える `hmargin` を供給した
上で既受理 `donor_common_avoids_finite_charts` を消費する。
同じ原型の実G2における
`hzero : Function.Surjective ((g9LiteralStarMatrix x y base extra order picks).map
(eval (fun _ => 0))).mulVec`
が未供給の限り、無条件GridSpanも公式切断もない。

再開は workspace root で `verify-sequence.sh "$PWD" <未受理module ...>`。
共有guardを保ち、既合格はハッシュ照合のみ。strict -j1 -M3350
warningAsError/22秒、独立leanchecker -v/17秒、最低MemAvailable
4,450,000 KiB。

局所4枝の初回有限合成は22.039秒（exit124、838,684 KiB）。
lookupを名前付き `G7PairedSlotResult` に分離した新ソースは共有lease
115秒、90秒の待機上限（exit75）で実行されず、Leanエラーではない。
元ラジカル補集合のraw liftは型を明示した試行でも22.056秒
（exit124、837,852 KiB）。どちらも独立K未実施。
`ThirdG7CentrePairLifts2018` はraw lift後の依存なので未実行。
これらは原ラベルの実全域被覆を受理済みとする論拠ではない。
固定された有限Sigmaで元 donor の層を進める
`g7_finite_literal_donor_layer` の候補も85秒の共有lease待機で
未実行。元の `GridSpan` の数学的不足を待機失敗と混同しない。
21:33 JSTに全ジョブ停止、合格5モジュールのハッシュを照合済み。
