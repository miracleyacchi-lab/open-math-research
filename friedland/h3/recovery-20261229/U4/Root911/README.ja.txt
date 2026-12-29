長方形 H3　U4　一般化した送り手の配置と残る32組
2026年12月29日　Lean 4.33.1
親は research/h3-recovery-20261229 の Root903
5bb3ec1eca7226edca5a277375b352110821e63a からの差分。

L = a+b−2、R = ⌈abc/(L+c)⌉、E = ab−R、s = ⌊(E+72)/L⌋。
RectangularH3.Upper.Ridge.Fine.list910 の32組の内訳は s=8 が4組、s=9 が28組。
exact910 で重複がないことと次の共通条件も確認。
48≤a≤55、a≤b≤60、c≤223、L≤108、E+72<10L。
k=⌊R/c⌋、v=R−ck、Y=E−kL とおくと k=8 または9、0<v≤c/2、
0<Y、Y+k(k+1)<L。すべて第24版第8.105節の「次の一点を単独では置けない」範囲。
vL−cY<v(L−Y−k(k+1)) も成立する。単独の k+1 点切片に余る条件を
切り捨てると不足することを表す。一般の構成で不可能という意味はない。

Multi904 は固定の二つの送り手という制約を外し、各送り手の次数ごとに
行き先を変えられる。次数1の対を二つの切片で分ける際、複数の候補から
指定した送り手だけを使う。Broad905 が実際の格子に接続する。
Route906 は送り手4組までの明示証人の検査器。Edge907 で16組を検査、
Read908.grid と Joined909 内の Fine.all909 により GridSpan を証明。
Fine.split910 が旧48組を16組と32組に重複なく分ける。

reduced911 は任意の P について RootPortFourth198 P ↔ RootPortFourth198 (final911 P)。
official911 はリスト外の U4 を閉鎖。outside911 は上の数値範囲の外を処理する。
remaining911 は32組すべての GridSpan を直接要求する。fourth911 にこれを
与えると任意の P の U4 が得られる。combine911 は旧5入力同値を受け取り、
H3 ↔ (U2 ∧ remaining911 ∧ FA ∧ FB ∧ FC) を証明する。
この版では32組の全証明、U2、FA、FB、FC は未完。Root269 の再検査は別途必要。

分割ファイルは parts.sha256 を照合し、番号順に連結して whole.sha256 を照合。
展開後、Root903 まで復元した作業ルートを引数に bash replay911.sh を実行する。
ORDER911 と SHA256SUMS911 に依存順・ハッシュを保存。ソース、検証ログ、
独立 leanchecker 記録と olean を work/ に収録。
