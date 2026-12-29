長方形 H3　U4　商8～11に残る長さの上限
2026年12月29日　Lean 4.33.1
親は research/h3-recovery-20261229 の Root856
ed0b4aaabf75970b8073677c745d1df148f72ff1。親からの差分。

L = a+b−2、R = ⌈abc/(L+c)⌉、E = ab−R、s = ⌊(E+72)/L⌋。
RectangularH3.Upper.Ridge.reduced865 によって、任意の P について
RootPortFourth198 P ↔ RootPortFourth198 (final865 P)。
final865 は P と box865 の連言。元の引数のままで再使用できる。
official865 は box865 の外側に対する直接の U4 証明。
必要な範囲は 48≤a≤69、a≤b≤90、L≤136、2L<c+54、c≤318、
8L<E、E+72<12L。さらに s が 8, 9, 10, 11 ならそれぞれ L≤106,116,124,136。
この時点で残る範囲の閉鎖、U2、FA、FB、FC は未証明。

新しい配分補題 boost855 と既存の fair792 を Fund859 で区間に適用。
Pay860 により E²/(E−L) の単調性と短い幅の評価を用いて端点の支払いを証明。
Flight861 が Pilot857 の各判定を GridSpan に変換する。商ごとの59区間を
Tab858 でカーネル検査し、Atlas863 が全件を統合。Bound862 で階数一定の
区間の右端から元の点に戻す。Cap864 は幅ごとの体積上界を用いて c≤318 を証明。
combine865 は旧5入力同値を受け取る一般定理。全入力の無条件証明ではない。

分割ファイルは parts.sha256 を照合し、番号順に連結して whole.sha256 を照合。
展開後、Root856 まで復元した作業ルートを引数に bash replay865.sh を実行する。
ORDER865 と SHA256SUMS865 に依存順・ハッシュを保存。ソース、検証ログ、
独立 leanchecker 記録と olean を work/ に収録。
