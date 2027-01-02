# 長方形 H3 の U2　中央域の低側の証明

2027年1月2日。Lean 4.33.1。共通名前空間は RectangularH3.U2Jan です。前の保存版のうち、低側で条件が残るという記述をこの追補で更新します。研究用の最終命題 claudeU2Closed は未完です。

## 結論

work/U2CentralFinal.lean の Latest.low は次を証明します。L=a+b−2、c=L+t、R=⌈abc/(L+c)⌉、m=⌊R/a⌋、D=2m−b とします。期待階数と R の一致には LowLayout.expect を使います。

- Boundary.Core は 5≤a≤8、2001≤b、5≤t、t+6≤L、19226≤b ならば b<4t+540、さらに b≤19225 かつ t<610 かつ D<260 となる場合を除外するという条件です。
- この Core で 100t≤43b なら GridSpan a b c (expected a b c) が成り立ちます。Edge の除外も、合同条件も、幾何学的実現の仮定も不要です。
- 以前の一様な調整法で全288通りが失敗した (5,2001,2671) と (6,2001,2672) について、Latest.two_endpoints は上端であること、失敗の記録 Next.Unpaid、GridSpan を併せて証明します。別経路として U2Pay73 と U2PayAmple に各群で異なる調整値を使う解法も残しました。

GridSpan は定義された有限格子上の接空間の全射性です。この段階で Friedland 予想全体や U2 全体を結論していません。

## 第24稿 §8.44–8.48 と今回の追加証明

1. U2Reverse と U2Twins で、互いに反対を向く2群の関係を対応付けます。向きごとの本数が大きい側の行を残し、少ない側を異なる逆向きの行に一つずつ割り当てます。同数の場合も向きを一意に決めます。
2. U2DualRows と U2ShapeMain で、対になった2行の和を一つの関係として使います。patch_fits は各々の行き先の群の外で元の係数が復元されることを示します。共有前の関係をただ削除する手順では成り立たない条件です。
3. U2MainCuts と U2MainHall で全ての群の部分集合に対する Hall 条件を証明します。2群だけの場合の必要本数は両方向の大きい方になります。U2MinorInverse、U2PickTwin、U2CoreCells、U2JointStart は対応する右逆行列と受け手ごとの射影を構成します。
4. U2Exchange73、U2TiedFeed、U2SharedSeats で式（73）の補間を満たす通常列と星の列に、共有関係を課します。U2JointChart で局所的な階数条件と射影条件を結合します。U2JointAdjacent は隣接する2群の全射性も同じ共有関係で証明します。
5. U2LiftJoint の Relay.Plan.from_joint で全受け手の条件を元の格子の問題へ戻し、U2WholeLow の LowLayout.grid_all で算術と接続します。U2CentralFinal の Latest.central_iff は任意の追加条件 P で中央域の残余を高側だけに還元します。

## 高側と補題8.10

補題8.10 は前の保存版の work/U2Lemma810.lean にある Repeat.lemma810 と lemma810_exists です。今回の U2United.log で依存公理を再確認しています。第24稿の原文は base/reference/Friedland-V24.tex です。原文の SHA-256 は 786e66283a4e056daf832f70ff8357bc6cdc0aef5854fef35bb4fde2e1412ab7 です。

U2Global86 の Repeat.Fill.Shared.ordinary86 は Core、¬Edge、43b<100t の下で Ordinary86 を証明します。U2Labels86、U2Assign86、U2Order86 で群と点の添字を Fin R に対応させます。U2Chart86 と U2Quot86 で選んだ群を消す全射と核を扱い、U2Minor86 で全受け手に共通な第二因子と第三因子の行列によって通常列に関する階数条件を同時に満たします。

ここで得た局所的な補助変数にはまだ自由度があります。§8.49–8.51 の W、W′、Ψ に由来する差商列と速度を同じ幾何配置で実現し、式（77）の条件から接空間全体へ接続することが必要です。Ordinary86 から GridSpan へ進む無条件の定理はこの版には含まれません。

## 有限計算

- U2Advance97 の Advance97.all_certified と minVol は、全56,018行の有限表で97行を直接証明し、残り55,921行の体積 abc が1920以上であることを示します。残りの件数は Narrow.Left で絞る前です。最小体積の例 (5,16,24) は first_unlisted で確認できます。
- 前の92行に、(7,10,27)、(7,9,30)、(5,15,25)、(5,13,29)、(5,14,27) を加えました。証明の入力は整数で符号化した行とピボット選択です。最後の3件では拡大体での計算を二進行列に展開し、初期化と4区間の消去証明を合成します。Lean のカーネルが各区間を検査します。
- U2Exact73 と U2Test73 は大域的な一律の数値閾値を外し、表の各行と行の組について整数条件を検査する Exact73.checkAt と、その成立から GridSpan を得る sound を証明します。U2United の6例 (5,51,71)、(6,51,72)、(7,63,90)、(5,120,175)、(6,116,170)、(7,143,210) は旧 ShortLeft に属し、かつ GridSpan が成立します。この6件は上の97行とは別の集合です。
- Latest.finite_iff、short_iff、high_iff は未解決の領域を正確に記述する同値定理です。Miss は全ての非負整数 z で checkAt が失敗することを指します。この判定の失敗は反例を意味しません。表の全行、中央有限域、高側、および旧証明と最終定理名の接続に作業が残ります。

## 再検査と保存

[前の保存版](https://github.com/miracleyacchi-lab/open-math-research/commit/412e0a7f47dcfd12aa15d80e10f69ac78d5ad232) の U2_20270102_Continue.zip の SHA-256 は 0ffdf0fedbf3a3322a0f5711a053734f31c698c163290723597ddad38a5e1037 です。先にその版の手順で環境を用意し、その後この追補を同じ階層に展開してください。Lean ランタイムと Mathlib 自体は前の保存版に記載した別配布物を使います。

- extra-modules.txt は今回の60モジュールの依存順です。前の458件と合わせて518件です。各 .log にはコンパイル時の出力、.check には leanchecker -v の出力があります。U2DualRows は定義のみなので .log は空です。U2United の検査で依存公理は propext、Classical.choice、Quot.sound の範囲内です。
- bash verifyExtra.sh hash で追補のハッシュを照合できます。bash verifyExtra.sh replay は全追加モジュールを再検査します。再ビルドは作業用コピーで bash verifyExtra.sh rebuild を実行してください。GitHub のソース保存版には .olean を含めていません。
- [公式PR #434963](https://github.com/lefttosolve2/open-math-agents/pull/434963) は4枝への分割と H1 の証明を提出したものです。今回の追補は研究用です。公式 H2、H3、H4 の全域の解決やマージは主張していません。
