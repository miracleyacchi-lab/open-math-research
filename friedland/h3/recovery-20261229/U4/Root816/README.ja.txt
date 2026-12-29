長方形 H3・U4　商16と17
親は Root800（ae5454646d3bb08b9bfd3edfb5e013f506d3d838）。
L=a+b−2、E=ab−expected a b c。
RectangularH3.Upper.Ridge.high816は
Strict a b c、48≤a、L+5≤c、16L≤E+72 から GridSpan を直接証明する。
reduced816 は任意の Scope で元の RootPortFourth198 と縮約先の同値を与える。
U4 はこの時点では完了していない。残る候補には 8L<E、E+72<16L、2L<c+54 が必要。

第24版の 8.112～8.115 に基づく幾何の Lean 証明を再利用した。
従来の一括評価で標点数が過大になる場合は一つ減らす。
Cover806 では E と第三辺を上側、r を下側に丸め、同一区間で小幅の二次不等式を排除する。
Endpoint809 は E の区間と第三辺の右端の対応を証明する。
Walk810 と Gate811 が各分割から実際の Plan または GridSpan を回収し、
Plateau813 が右端での結果を元の第三辺へ戻す。
Score808 の証明に使うのは decide +kernel による商17・16の二つ。
同じファイルの #eval は探索用で、商15・14で false と出るのはこの検査の適用範囲外。

復元時は parts.sha256 を照合し、番号順に結合して whole.sha256 を照合後に展開する。
Root800 まで復元した作業ルートを引数として bash replay816.sh を実行する。
ORDER816 が検証順。work/ に各 Lean ソース、olean、厳格検査と leanchecker のログ、ハッシュを同梱。
