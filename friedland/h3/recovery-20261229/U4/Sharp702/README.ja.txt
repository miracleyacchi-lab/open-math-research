Friedland 長方形 H3 U4 / 第24版の 2(k−1) と強い (49)(50) / 702
2026-12-29 JST / Lean 4.33.1 / 親 Paired686 e88dc155c71a2e2ab12ad1c2a133dbc842ff7599
前提は L=a+b−2, R=expected a b c, E=ab−R, j=k−1。
・第24版 §7.61–63、§8.112 と第22・23版の照合は Limit680/references を参照。reference は過去の Paper724 草稿で、原典比較用。ビルドには work の修正版と検証済みの親だけを用いる。
・Heights687 ～ Live698 で標点対の同時選択、両側高階数および一側低階数の両向き、各接空間の直和、消滅しない H_j を扱う。Guard692 は親の Avoid686 で従来の行列式仮定を証明した。
・Sharp699 の paper724_both_strong_49_50_on_the_genuine_expanded_plane_at_two_h1730 は、元の同一最大記録 w,p で 2j≤w から両方の強い式を導出。旧閾値 j+(a−1) との間を解消。
・Grid700.cuts700 は高い w を上記と restrict673 で、小さい w を元の B₂ と short674 で排除。plan700 は実物の Bank29.offer91 を使う。GridSpan に幾何公理や供給仮定を追加しない。
・Table701 の rows701 で Table680.table の全5374組について無条件の GridSpan。個数・三つ組の重複なしの証明は親の Table680 にある。boundary701 は (48,48,289;1739) の直接証明。
・Official702 の reduced702 は任意の P で U(P) ↔ U(final702 P)。U=Backwards107.YearEnd.RootPortFourth198、final702 は final668 の残りから hasPlan702 の成り立つ全域を除く。omit702 は上記全5374組を除けることを独立に明示。共有点側は Shared635 で完了。高欠損側には上記条件の網羅が残る。5374組が前の公式スコープに含まれていたという主張はしない。U4 全域の無条件証明ではない。
・16モジュール全てを警告をエラーとする通常の Lean と独立した leanchecker で再検査。ログ・各ソース・オブジェクトのハッシュと実測時間を work 内に記録。主要結論の #print axioms は propext, Classical.choice, Quot.sound のみ。
復元
 同一ブランチの親一式は Paired686 の README.ja.txt に従う。分割ファイルをコマンド順で結合し whole.sha256 と照合後、空ディレクトリに展開。
 bash replay702.sh /Paired686展開先 /Limit680までの累積親 /input /未作成の絶対パス
 Paired686 を復元済みなら work 内の新しい .lean を既存の work に置き、ORDER702 順で ./check を実行すればよい。
