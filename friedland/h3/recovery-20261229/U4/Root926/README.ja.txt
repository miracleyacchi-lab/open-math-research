長方形 H3　U4 の残余を四つの格子命題に限定
2026年12月29日　Lean 4.33.1
親は research/h3-recovery-20261229 の Root911
14583e05fa57ae66b3f6bc403a88db9c99365e56 からの差分。

RectangularH3.Upper.Ridge.reduced926 は任意の P について
RootPortFourth198 P ↔ RootPortFourth198 (final926 P) を証明。
final926 は P と Fine.list925 への所属の連言。元の U4 の引数を全て保つ。
official926 は4組の外で U4 を閉じる。outside926 は a≥54、b≥58、
c≤208、211≤c、または L が偶数なら成立することを示す。
exact926 は remaining911 と四つの GridSpan の連言 remaining926 との同値を証明。
fourth926 にこの連言を与えれば任意の P で U4 が従う。combine926 は旧5入力同値を
仮定すると H3 ↔ U2 ∧ remaining926 ∧ FA ∧ FB ∧ FC を与える。
過去の Root269 全体の依存関係を再検査したという意味ではない。

L = a+b−2、R = ⌈abc/(L+c)⌉、E = ab−R。表の s は ⌊(E+72)/L⌋。
Mix918 と Join914 での s は第24版第8.105節に合わせて k = ⌊R/c⌋ を表す。
v = R−ck、Y = E−kL、κ = Y+k(k−1)。
第8.105〜8.107節の共有点と、第8.100〜8.104節の奇数の扱いを組み合わせた。
Mixed912〜913 は単独切片に限定して通常の支払条件を要求。
Joint914 と Blend915 では同一の行列に、共有点と単独切片の奇数を調整する列を置く。
Cast916 と Share917 でこの行列の列と実際の接行列との関係を証明し、
共有点を置いた対の全射性から GridSpan を導く。Mix918 は割当の算術検査器。
Stage920、Base921、Board922、Count923 により算術証人から格子証明まで接続。
Case919 の28証人を Joined924 で統合し、Fine.split925 が32組を28組と4組に
重複なく分割する。検査には decide +kernel を用いた。

未証明の4組は candidates926.tsv に記載。全て L が奇数で 0≤vL−cY<v。
共有点を持つ各対の必要本数 2κ−L を偶数に切り上げると総余裕を超える。
これは今回の特定の割当方式の限界。四つの格子命題自体が偽という主張ではない。
U2、FA、FB、FC はこの差分では閉じていない。

parts.sha256 を照合し、番号順に連結して whole.sha256 を照合。
展開後、Root911 まで復元した作業ルートを引数に bash replay926.sh を実行。
ORDER926 と SHA256SUMS926 に依存順・ハッシュを保存。
ソース、検証ログ、独立 leanchecker 記録と olean は work/ に収録。
