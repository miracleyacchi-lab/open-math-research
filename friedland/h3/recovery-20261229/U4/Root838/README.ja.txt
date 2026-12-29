長方形 H3・U4　商14の全域
親は Root828（0d1567a1870e32dc62011da08a9fcea5d15f726d）。
L=a+b−2、E=ab−expected a b c。
RectangularH3.Upper.Ridge.high838 は Strict a b c、48≤a、L+5≤c、14L≤E+72 から
GridSpan を直接証明する。reduced838 は任意の Scope で元の U4 との同値を証明する。

商14は Root821 を使い、172≤L≤215 に制限。第24版 §8.112～8.115 の標点数の判定に
旧版のシフト付き切片の ShiftRoute.grid を併用した。位置のずれは 1 または 2。
例えば (87,88,374) はずれ 2 で通る。この個別の直接証明も Long834 に収録。
Band832 の算術検査は Strip83300～10 で4幅ずつ実行した。Book837 が全範囲を、
Fourteen836 が判定から元の幾何学的結論への接続を証明する。
残る候補には L≤215、a≤108、b≤169、c≤1256、8L<E、E+72<14L、2L<c+54 が必要。
U4 全体はこの時点で未完。

parts.sha256 の検証後、番号順に連結し、whole.sha256 を照合して展開する。
Root828 まで復元した作業ルートを引数に bash replay838.sh を実行。ORDER838 は依存順。
work/ にソース、olean、独立検査記録とハッシュを同梱。
parents/ は以前の h438/partners で検証済みの ShiftGrid、ShiftBudget、ShiftRoute の同一データ。
