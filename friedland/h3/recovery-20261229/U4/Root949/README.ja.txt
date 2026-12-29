長方形 H3　U4 全域証明
2026年12月29日　Lean 4.33.1
研究用ブランチ research/h3-recovery-20261229 の Root926
1a29b61c9ab7983d5fcbfa1cbf0e9e9d4b79bca0 からの差分。

最終定理は RectangularH3.Upper.Ridge.fourth949 (P : Scope) : RootPortFourth198 P。
P に条件を課さない。U4 はその P = fun _ _ _ => True での特殊化。
RootPortFourth198 の元の前提は Root949.log に出力。残余の証明を仮定しない。
dropFourth949 は旧5入力の連言を4入力の連言に落とす。
combine949 は旧5入力同値を引数に取り、格子版 H3 と U2 ∧ FA ∧ FB ∧ FC の同値を与える。
この差分は過去の Root269 の再実行と、U2・FA・FB・FC の全域証明は含まない。

第24版の第8.100〜8.110節で用いる共有点と奇数条件の処理を参考にした。
k=⌊R/c⌋、L=a+b−2、E=ab−R、Y=E−kL、κ=Y+k(k−1)、v=R−ck。
残っていた4組では、共有点のある対ごとの必要本数 2κ−L が奇数である。
2対をつなぐ同一の交差を使い、両方向を合わせて各対に1本ずつ割り当てた。
具体的には外部点 S の対角を (x_U+x_K)y_V として、一方の先頭切片が持つ
基準点 K の腕によりまず x_U y_V の寄与が一方で消える。他方に同じ交差の
この方向を使える。他方が零になった後、逆向き x_V y_U が使える。
各対の第2切片でも外部点の対角の和を残す。この条件を捨てていない。

Cells927〜Cost929 はこの和を含む線形条件の独立性と個数を証明。
Labels930〜Read932 は点を重複させずに座標を選び、各条件を行列から導出。
Ready933 と Joint934 は両側の開条件を同時に満たす同一の座標を与える。
Shift935〜Grid941 は二対の四切片を同じ接行列で扱い、他の切片と結合。
Mix942 と Case943 は割当を算術検証。Stage944〜Count947 は割当を読み、
共有する交差を通常の交差に重複計上していないことも含め、GridSpan を導く。
End948.lean では名前空間 RectangularH3.Upper.Ridge の
four948 により四つの格子命題を直接証明。Root949.lean が旧全域縮約と合成。

最後の4組と対応する格子命題
  a    b    c     R    k   v   2κ−L    連結した対の組数
 48   53   210  1729   8  49    59       14
 50   57   209  1897   9  16    55        4
 51   56   209  1901   9  20    59        5
 53   54   209  1905   9  24    63        6

全26モジュールのソース、olean、独立 leanchecker 記録、モジュールごとの検証時間を収録。
各 Case943 は decide +kernel を使用。fourth949 と U4 の依存公理は
propext、Classical.choice、Quot.sound のみ。
分割取得時は parts.sha256 を確認し、番号順に連結して whole.sha256 を照合。
Root926 まで復元した作業ルートを引数に bash replay949.sh を実行。
ORDER949 と SHA256SUMS949 に検査順およびハッシュを保存。
