長方形 H3　U4 の上側境界を商12まで下げる
2026年12月29日　Lean 4.33.1
親は研究用ブランチ research/h3-recovery-20261229 の Root838
86644212085da02060d813cbbdd2466d43b44621。親からの差分。

L = a+b−2、R = ⌈abc/(a+b+c−2)⌉、E = ab−R、s = ⌊(E+72)/L⌋。
論文中の ⌊R/c⌋ とは区別する。名前空間は RectangularH3.Upper.Ridge。

1. 前の作業環境の未保存分を検算して収録。Root846 の high846 は商13以上をカバーする。
   35区間は Line84000～34、集約は Book845。親は商14以上を扱う。
2. Root854 の high854 は Strict a b c、48≤a、L+5≤c、12L≤E+72 から
   GridSpan a b c R を仮定なしで導く。公式 U4 の hard 等は使わない。
   商12で 122≤L≤215 を導き、Q84900～46 の47区間を Book853 に統合。
   Bank848 の判定には ShiftRoute と Circular の証明を併用。
   計33組の配置は Circular8470～4、GridSpan への変換は Range850.circ850。
   Finance851 で 178≤L なら 2L≤c+48 を証明。Twelve852 が算術と幾何を接続する。
3. Root856 の cut856 は任意の P に対し元の RootPortFourth198 P と
   RootPortFourth198 (short856 P) の同値を証明する。short856 は P に
   L≤215、a≤108、b≤169、c≤1256、2L<c+54、8L<E、E+72<12L を付けたもの。
   combine856 は既存の5入力同値を受け取る一般定理で、旧 Root269 の新規実行を含まない。
   この時点で U4 全域、U2、FA、FB、FC、H3 全域の証明は未完。
4. Upper.Move.boost855 は列ごとの追加の方向を用いて2種類の負荷を同時に平準化する。
   この補題は上の商12に依存しない。第24版の §8.112 以降と既存の Equal791 を参照。

圧縮ファイルを分割して取得した場合は parts.sha256 を確認し、番号順に連結して
whole.sha256 を照合する。展開後に SHA256SUMS856 を照合する。
Root838 まで復元し、h438/partners の Circular と CircularBridge を含めた
作業ルートを引数として bash replay856.sh を実行する。ORDER856 は依存順。
work/ にソース、olean、検査記録、ファイルハッシュを収録。
