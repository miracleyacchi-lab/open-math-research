# 旧純G9切断と新奇数需要・広幅枝の交差
原資料：固定コミット 51158e9def41f86190931cd2f2287763597551c4 の
Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2045/Third/Verified/OfficialAfterG9Pure/OfficialAfterG9Pure.lean
（Git blob 5ea67ff2ca05db6efac0e97406b9d460925d6d3b）。
元 thirdG9PureHitNext は (13,90,104) または (13,91,105) のちょうど2点。
元定理は g9Pure13_90_actual_grid_next / g9Pure13_91_actual_grid_next を消費。

新 g9_odd_wide_grid1444 の 2t+1≤a と 6≤t で、a=13 なら t=6。
最初の点は L=101、expected=594、c=104。R=u+(6−q)+6v と
c=u+1+v から 5v−q=485。従って 5∣q だが 1≤q≤4 に反する。
次の点は L=102 なので需要 (t−1)(L−t)=480 が偶数。いずれも交差しない。
これは原ソースと算術による監査であり、全P37祖先の交差空性や生存件数、
新公式除外の証明ではない。

別義務：u=2 は単独普通ペア（循環橋の別証人が必要）。奇数 u は
最終通常ラベル u−1 と特別ラベル u の同一混合バンクに対する同一点hLocal。
u=0 は通常ペア無し。t=4,5 は局所ペア型に入るが広幅のStep A予算と特別点の
openが未供給。t≤3 はその局所ペア型外。小q・幅v・幾何次元条件不成立も分離する。
