# 中央領域：00:27 継続
本段階で無条件 GridSpan と新規公式除外はない。split checker、有限行の不等式、元の循環差分を別々に証明した。公式根との積集合を検査した件数ではない。一括ベンチマークは小規模で、旧全数を再走しない。

## 厳格 Lean / 独立 kernel 合格（標準3公理）
- CentralProofPilot0005（元 R3 と完全同一、旧回は待機のみ）：central_tree_reflect0005、fifth_cell_check_sound0005、reflected_fifth_avoids0005、fifth_smoke_points0005、first_smoke_sound0005。第五の小矩形は分割なしが false、分割＋有効な空枝が true、二つの実剰余17点を検証。別の第一判定小矩形は30算術点。S 4.856秒 / 2,597,740KiB、K 1.824秒 / 2,148,308KiB、待ち56.553秒、保持6.792秒。
- CentralScaledPilot0027：full_fifth_box_all_residues0027：a=25、b=2000..2127、t=1800..1927 の全実剰余の FifthResidueArithmetic0005（1葉、25剰余の各3ピークだけ）。first_128_box_sound0027：a=200、b=1300..1427、t=150..277 の FirstArithmetic0005（2葉）。2つは各16,384算術点、クリップは全点で成立。点ごとの検証なし。S 3.652秒 / 2,584,624KiB、K 1.731秒 / 2,160,752KiB、待ち130.983秒、保持5.489秒。
- CentralFourthPoint0027：第四の点検査を厳密な符号付き整数で再計算、(68) および (74)–(76) の全受信先を同一 k, λ で確認。fourth_point_smoke0027: fourthPointCheck0027 25 500 100 2 270=true。fourth_unfunded_rejects0027: λ=0 は false。第四矩形判定 V.6 の一般化ではない。S 4.428秒 / 2,620,000KiB、K 1.994秒 / 2,187,996KiB、待ち85.991秒、保持6.527秒。初回はexit75（未発動、再検証ではない）。
- CentralCyclicPrefix0027：floor_jump_zero_or_one0027 と prefix_closed_diff0027。論文元定義の純粋な剰余符号と、供給−要求の第一差分を k=2、全整数添字で一致させた。床ビット0/1を仮定で与えず、0≤h<aから証明する。S 4.611秒 / 2,604,056KiB、K 1.825秒 / 2,147,848KiB、待ち79.808秒、保持6.541秒。R1のLean式展開の診断は保存、同じ数学のR2で合格。

- CentralPrefixSpread0027：prefix_accumulated_eq0027、prefix_actual_cycle_zero0027、prefix_scaled_spread0027。第一差分を累積し、実k=2循環が0へ戻ることと、元の符号付き重みおよび4a補正の上界を得た。S 4.342秒 / 2,588,336KiB、K 1.984秒 / 2,147,732KiB、待ち119.557秒、保持6.447秒。R1は先頭負号のLean構文診断だけで、独立未実施。R2は標準3公理で合格。

## 未充足
PHYSICAL-GAP.md を参照。第五容量全部、gcdによる実軌道平均、各ゲートの配分から同一原座標・同一受信先の実接行列を満たす幾何、公式Cap/Scopeの消費。表の外部集計を合格件数としない。前版・統合稿・既合格は変更なし。公式提出なし。
