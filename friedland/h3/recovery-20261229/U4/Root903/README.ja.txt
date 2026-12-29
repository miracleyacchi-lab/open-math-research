長方形 H3　U4　旧5入力同値に代入可能な48組の明示的な命題
2026年12月29日　Lean 4.33.1
親は research/h3-recovery-20261229 の Root894
d52c8b7e097c178e9d4199cfa33e750c2d6a6e80 からの差分。

L = a+b−2、R = ⌈abc/(L+c)⌉、E = ab−R、s = ⌊(E+72)/L⌋。
名前空間は RectangularH3.Upper.Ridge。候補は Fine.list902 にある。
reduced903 は任意の P について元の U4 の仮定を残した同値
RootPortFourth198 P ↔ RootPortFourth198 (final903 P) を与える。
official903 で48組以外の U4 は閉鎖。outside903 は a≥58, b≥68, c≥237,
L≥115 の少なくとも一つを満たす U4 を閉鎖。Fine.exact902 は候補数と重複の
不存在、商8,9,10の順に4,41,3組であることを検証した。
remaining903 はこの全48組の GridSpan a b c (expected a b c) だけを要求する。
fourth903 は remaining903 があればどの P でも U4 を証明する。
combine903 では旧 H3 ↔ (U2 ∧ U4 ∧ FA ∧ FB ∧ FC) を引数に取ると、
H3 ↔ (U2 ∧ remaining903 ∧ FA ∧ FB ∧ FC) が成り立つ。順向きには48組全てが
H3 の範囲内にあることを利用。従って個別の過去の除外条件の判定は不要。
U4 単独と無条件の48組の必要十分性は主張しない。H3 全体についての同値である。
この版で48組、U2、FA、FB、FC の全証明は未完。旧 Root269 の仮定は一般形で保持。

Swap895 は送り手の置換と逆置換、各切片の標点の重なり、余りを回収する対、
各切片の配分を自然数で検査する。Swap896 はそれを RoutedPlan に変換して
複素数上の配置から格子へ接続する。New897 の35組と New899 の29組はそれぞれ
この方法の証人。Direct901 は既存の Outside.Batch.gridFlex の2本の上限を
別々に直接検査し、さらに12組を証明。Fine.fullPartition902 と smaller902 により
Root894 の124組は35+29+12+48の互いに重複のない和である。
探索コードの正しさへの依存はない。すべての証人を Lean のカーネルで計算する。

分割ファイルは parts.sha256 を照合し、番号順に連結して whole.sha256 を照合。
展開後、Root894 まで復元した作業ルートを引数に bash replay903.sh を実行する。
ORDER903 と SHA256SUMS903 に依存順・ハッシュを保存。ソース、検証ログ、
独立 leanchecker 記録と olean を work/ に収録。
