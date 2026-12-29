長方形 H3・U4　辺長の和による全域縮約
親は Root816（91be3d21669f2e2bce49e1c4a5f251a066c6723d）。
L=a+b−2、E=ab−expected a b c と置く。

RectangularH3.Upper.Ridge.long821 は Strict a b c、48≤a、L+5≤c、8L<E、
216≤L から無条件に GridSpan を証明する。8L 以下は Close731 を再利用。
official821 は box821 外の U4 全域を閉じ、reduced821 は任意の Scope に対する同値を与える。
U4 本体の未処理候補には L≤215、a≤108、b≤169、c≤1256、8L<E、E+72<16L、
2L<c+54 の全てが必要。これは必要条件であり、箱内の全組が未解決という意味はない。

第24版の右端化と第8.112～8.115節の数値評価、既存の Plan と物理的な（49）（50）を使用。
2L<c+54 より (3L−53)E≤abL となるので区間の左端を調整した。
Mini812 は判定式を独立に計算し、Bridge815 が元の判定式と一致することを証明する。
商11～15の分割表を decide +kernel で検証し、Plateau818 で各判定から実際の証明を復元する。
商8～10は Root800 の region798、商16以上は Root816 を用いた。

復元時は parts.sha256 を検証し番号順に連結、whole.sha256 を照合後に展開する。
Root816 まで復元した作業ルートを引数に bash replay821.sh を実行。
ORDER821 は依存順。work/ にはソース、olean、各検証記録を同梱。
