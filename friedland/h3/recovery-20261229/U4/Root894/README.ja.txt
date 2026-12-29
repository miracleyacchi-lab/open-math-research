長方形 H3　U4　候補を124組に限定する同値
2026年12月29日　Lean 4.33.1
親は research/h3-recovery-20261229 の Root865
97217ad2178bdecd8ed2b97bf10e1bfb4128e22e からの差分。

L = a+b−2、R = ⌈abc/(L+c)⌉、E = ab−R、s = ⌊(E+72)/L⌋ とする。
s は第24版で用いる ⌊E/L⌋ や ⌊R/c⌋ とは異なる。
RectangularH3.Upper.Ridge.reduced894 は、任意の P について元の引数を保って
RootPortFourth198 P ↔ RootPortFourth198 (final894 P) を証明。
final894 は P と (a,b,c)∈Fine.left893 の連言。
official894 はリスト外の U4 を解決。high894 は 11L≤E+72 の U4 を解決。
Fine.count893 で長さ124と重複のないこと、商8,9,10ごとに4,93,27組を検証。
Fine.shape893 により a≤59、b≤67、c≤236、L≤117。
この候補表は必要条件を表す。全項が旧 Unified269.fourth の引数を満たすとは限らない。
この版では候補全体の証明、および U2、FA、FB、FC の証明は未完。
combine894 は既存の5入力同値を引数に取り、そのU4だけを置き換える定理。
過去の Root269 全体の依存関係の再コンパイルを行ったという意味ではない。

Two868 と Paper869 では第24版の第7.58〜7.63節および第8.115節に対応する
(49)(50) を同じ拡大平面の p,w に適用。式の右辺は自然数の切り捨てを考慮。
Exact866, Unit867, Map871, Sieve872, Tables888 が範囲を網羅し、Gate873 と
Extract889 が各計算を実際の GridSpan に接続する。Round870 と Pack890 は
巡回配置の証人。Settle874 は共有点の対と単独の切片に対する既存証明を使用。
Orbit875〜Both881 は一般点で他の標点に対応する制約の階数が少なくとも
min(w,i) となることから、t 個の標点の共通核が零なら
p≤Σ_{0≤i<t} max(w−i,0) を導く。Stair882〜Entries885 で42組を解決。
Far886〜Far887 と Extra891〜Extra892 は別のずらし方による30組の証人。
Close893、Body894、Root894 で上記をすべて結合。

分割ファイルは parts.sha256 を照合し、番号順に連結して whole.sha256 を照合。
展開後、Root865 まで復元した作業ルートを引数に bash replay894.sh を実行する。
ORDER894 と SHA256SUMS894 に依存順・ハッシュを保存。ソース、検証ログ、
独立 leanchecker 記録と olean を work/ に収録。
