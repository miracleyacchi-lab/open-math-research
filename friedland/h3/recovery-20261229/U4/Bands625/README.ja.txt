長方形H3 U4 追加証明 Bands625 (2026-12-29)
Lean 4.33.1。U4全域は未完。公式定義 RootPortFourth198 に対し任意の P で
U4(P) ↔ U4(highScope (rejectedAll P)) ∧ U4(reducedGroup (rejectedAll P))。
rejectedAll は Accept31 / ready / fan / partialFan の全てに証人がないものに限定。
部分証明を仮定せず適用した結果は official/Bands.log の actualU4Reduced625、actualGrid625。
これらは VerifyBands.lean で元環境の宣言を再検査した時に構築する。通常の import 用には intake151/Both625.lean の引数付き定理を使用。
共通に48≤a≤b、L=a+b−2<c、E=ab−expected。次のどちらかなら GridSpan a b c (expected a b c)。
1. b≤60、5L≤E、10E≤51L
2. 64≤a、96≤b、b+15≤2a、6L≤E、4E≤25L
counts で python3 counts625.py を実行すると旧候補表から1の該当行を再集計。全前提の成立は未判定。残った4103行が全て未証明という意味ではない。
復元するには H3_U4_Parity526.zip (SHA256 23ef27bbad90d8c7b29298f1bded86eac4ae1cea656e0f996b4b012e24adb6d0) を展開し、その直下に本差分を重ねる。
親の START.ja.txt と FILES.tsv に従い入力を揃えて bash replay625.sh bands /input /work/new625 を実行。
GitHubで親を復元する場合は Parent526Delta.zip.00* を番号順に結合し展開。H3_U4_Kernel61.zip と H3_U4_Mixed493.zip を同じ場所に用意して python3 restore.py を実行。得られる parity が親の展開先。
