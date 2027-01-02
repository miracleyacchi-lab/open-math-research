# 第24稿の式 (77) と (86) をつなぐ Lean 証明

2027年1月2日　追加 7 モジュール　Lean 4.33.1

[基準の保存点](https://github.com/miracleyacchi-lab/open-math-research/commit/3fac6be2580414133d256ea56231c9622ba3ecbc) に対する追補です。U2_FAB_5823.zip と U2_SharedBasis_77_86.zip を同じ場所に展開します。既存ファイルの置換はありません。基準 ZIP の SHA-256 は `536cab505dde0825f3fea2de2568129bb4ddc163632fa10b96d8fb2ea672f875` です。

## 証明したこと

1. `work/U2Aligned86.lean` の `same_slopes` は全体で単射な傾きを受け取り、各点群の傾きをその制限にしたまま式 (77) の旗を取ります。二つの特殊値も全受け手で共有します。`same_rows` が局所系の傾き・速度と全体の点番号を照合します。
2. `work/U2Rebase77.lean` の `Assembly.rebase` は各基底ベクトルの像を指定の点番号に配置します。`blocks_eq` は全点群の張る部分空間が同じことを、`exact_intersection` は係数 w が W に属することと、再配置した点の一次結合が隣の点群の張る空間に属することの同値を示します。
3. `work/U2Supp77.lean` の `changed_basis_required` は、隣接二群の合計点数が b を超え、基本点数 p が自群の点数 M より少ない場合に、旗の支持条件を実現した行列が全小行列式非零にはなれないことを示します。基本点以外の一点を除いた行が張る空間には除いた行が含まれません。全小行列式非零なら残る点から選ぶ b 行がすでに全空間を張るので矛盾します。
4. `work/U2Kill77.lean` の `obstruction_realized` は a=8、b=20000、t=13337、c=33343 の実例でこの障害を証明します。実際に変更前の行列が存在し、すべての点群の張る空間を保ちつつ変更後に全小行列式非零が失われます。これは Friedland 予想にも原稿の結論にも反例を与えません。
5. 同じファイルの `kill_block` と `kill_preserved` は、受け手が取り除く行全体の張る空間が i+2 番の点群の張る空間と一致し、基底を替えても射影の核として使えることを示します。
6. `work/U2Reproject77.lean` の `Chart.reproject` は、取り除く行の張る空間が同じなら、変更前に非零だった射影のピボット行列式が変更後も非零で、変更前後の射影が非零定数倍まで一致することを示します。両者のピボット行列式を d、d′、射影を Q、Q′ とすれば、すべての w に対して d Q′(w) = d′ Q(w) です。
7. `work/U2Interface77.lean` の `High77.shared_upper` は中央帯の Core、非 Edge、43b<100t から `SharedBand` を導きます。傾き、速度、式 (77) の W、両方の射影、元の局所階数を同じ配置とその基底変更にまとめました。`fabproof/SharedOriginal.lean` の `Original.u2_fa_fb` により、元の U2 の有限側・無限側でこの結果を使用でき、前段と同じ FA・FB の二残余を保ちます。

## 残る数学的問題

`SharedBasis` の V.A が変更前の Y で、Y=D.rebase u V.A が変更後の行列です。`Transfer` の最後の同値を使うと、変更後の `Pair.Projected` で残るのは、変更後の点を射影した列に対する `Ranked` です。射影写像が定数倍で一致しても、射影するベクトルは変わります。元の `Ranked` をここへ代入することはできません。式 (77) を満たす変更後の基底と追加方向・切り詰め列が同時にその階数を実現すること、さらに局所列を全体の接行列に持ち上げることが必要です。全小行列式非零を無条件で再利用する方法は上記の実例で排除されます。

この追補は `claudeU2Closed`、`finite1275`、公式 H2・H3・H4 の無条件証明を含みません。公式への完了提出は行っていません。

## 検査

同じ Lean 4.33.1 と mathlib 環境で `bash verifyShared77.sh replay` を実行すると、累積版と追加分のハッシュを照合し、7 モジュールを leanchecker で再検査します。追加分をソースからコンパイルし直す場合は作業用の展開先で `bash verifyShared77.sh rebuild` を使います。ソースと検査ログは SourceShared77.zip、コンパイル済みファイルを含む版は U2_SharedBasis_77_86.zip です。
