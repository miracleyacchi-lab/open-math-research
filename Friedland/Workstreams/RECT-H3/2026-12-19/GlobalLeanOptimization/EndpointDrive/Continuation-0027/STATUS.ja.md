# 長方形H3 継続 0027

基準 600ed5323a6f183b135571bee04e9bb2d2e5b8c1（P33）。研究ブランチだけ。
公式最終型への無条件証明・公式提出は未完・未実施。
第4版・統合稿・既受理オブジェクトは引き続き固定。新しい受理だけを台帳へ。

独立に確認した現根の残存:
`RectangularH3.Backwards107.band_live_p33_0027` と
`g29_live_p33_0027` はそれぞれ (13,13,95) と (25,47,75) の
Strict・実P33 Scope・Capを返す。厳格8.280秒/3,183,472 KiB、
独立2.569秒/2,735,084 KiB。受理範囲は端点が課題であることまで。
GridSpanも切断も含まない。後の根に切り替えるときは新しいHitの非該当を
同じ方法で確認し、祖先Capを失わない。

第23版：指定のPDF・対応ZIPは当回の参照スコープにない403。
直接添付を依頼し、既得の第22版と元のLean成果で作業を続けた。
紙面との比較・13枝の残存ゲート・論文側課題は
`Audit/V23-SOURCE-AND-RESIDUAL.ja.md`。

中央：`CentralProofPilot0005` の修正版を両相受理し、反映の区間分割、
真のhの剰余、固定剰余の安全な符号付き包絡、算術的なシフト回避を確認。
小さい第一試験は30点、第五は分割で2点の具体条件を符号付きで確認。
一括試験 `full_fifth_box_all_residues0027` は a=25,b=2000..2127,
t=1800..1927 の16,384整数対を1葉・25剰余×3候補で覆う。
`first_128_box_sound0027` は a=200 の別の16,384整数対を2葉で覆う。
これは算術のテスト矩形で、公式残存やV.6全条件の適用を意味しない。
大きい試験の純Strict3.652秒/2,584,624 KiB、独立1.731秒/2,160,752 KiB。
第五の残り実条件、物理同一rankとGridSpanは未供給。第四は
`fourth_point_smoke0027` が実整数λ=270を受理しλ=0を拒否する同一
V22の点試験で、第四矩形全域とは異なる。

BAND終端の組み替え（物理係数を再検査しない）：
`BandGroupedPrefix0027.lean` に旧8連結群のソースを同じ証明のまままとめ、
行0–103の各 `rowLowerChecked1828` を1回の環境読込で受理。
厳格6.261秒/3,151,572 KiB、独立4.704秒/2,697,284 KiB。
`run-grouped-final-0027.sh` は残14行の両相SHAが揃うまで終了時結合を開始しない。
未受理の最新型 `grid_13_13_95_lower0027 : GridSpan 13 13 95 135` は、
既存の最後の集合104–119と上記prefixの合成だけを必要とする。

## 第二欠損の新公式切断（P34）

`RectangularH3.Four.grid_6_11_43 :
GridSpan 6 11 43 (expected 6 11 43)`（階数49）が無条件で受理。
厳格3.523秒（2,567,784 KiB）、独立1.881秒（2,156,644 KiB）。
元GF(2)の同じ係数を6データ片と結合モジュールに分けた。旧Old等式・
17行の判定を4+4+4+4+1に分割してPartsを元の型へ戻し、元のMixとProjを消費。
未分割の22秒停止は再走を続けず、証拠の値も入出力の型も変えなかった。

`RectangularH3.Backwards107.official_after_d2_six_eleven_0005 :
H3Exact ↔ Ends scopeAfterD2SixEleven0005` をP33に実適用して受理。
`scopeAfterD2SixEleven0005 = afterHit scopeAfterD2FirstPressure0005 d2SixElevenHit0005`、
切断は (6,11,43) の一点。厳格4.943秒/3,186,072 KiB、独立2.345秒/2,740,952 KiB、
許容3公理。旧P32の正確な4候補と二つの一点切断により、D2残りは
(4,25,66),(4,27,72) の2点。旧GF(5)データの前処理は保存したが、
その2点の受理・公式除外はない。追試で旧全域を再構築していない。

`P34LiveAndExactD20027.lean` では
`RectangularH3.Backwards107.p34_second_exact_two_0027` と、BAND/G29の
Strict・P34 Scope・Capを同時に両相確認。厳格5.319秒/3,198,000 KiB、
独立2.657秒/2,743,092 KiB。第2欠損の残り2点の網羅と逆方向の実存を含む。

中央の実係数への前進：
`prefix_closed_diff0027`、`prefix_accumulated_eq0027`、
`prefix_actual_cycle_zero0027`、`prefix_scaled_spread0027` を両相で受理。
実ラベルの `actual_orbit_sum_twice_0027` は
`2*Σ_{i:Fin a} (((i+j)*h)%a) = a*(a-gcd(a,h))`（任意j、a>0）。
Fin(gcd)×Fin(a/gcd)と互いに素な乗算の置換によるため、全a剰余平均ではない。
`actual_weighted_orbit_mean_0027` で符号付き3係数まで消費（Strict3.004秒、
独立1.700秒）。さらに `reflected_fifth_avoids_actual_prefix_0027` は
実 prefix の最小位置pを選び、実C′のスケール、実オービット平均、
式(81)の幅4を同じ原ラベルで供給する。元 `reflected_fifth_avoids0005` の
hspread/hmeanを仮定から除去。Strict3.763秒/2,572,856 KiB、
独立1.864秒/2,149,448 KiB。残る第五の算術入力は符号付き包絡 hF、
幅・offsetと輸送コスト条件。残余容量や原配置の同時階数は未証明。
したがって中央の物理GridSpan・公式除外は0。

G29: 受信側で元608ラベルの計数、実Zの商核、実列のspanへの帰属、
元配置のドナー列 `donor_cut_actual_mem0005` と局所ピボットdetを両相受理。
`g29_grid_of_exact_projected2342` を満たす受信先0の正規Completion全射、
同じrawの実フレーム＋全25受信先hTailは未供給（完全rank 0/25）。
受信側 PrefixBudgetCore のStrict22秒停止はK未実施。
ZeroRawSeed/PhysicalTailReadの最初の不足importは修正済みで未再検証。
旧34/38・1192テープ受理・1224生成のみは固定。G29公式除外なし。

G9: `ThirdG8RankDP0027` の接頭コストの正確な緩和最小値、
実原ラベルのgainと費用の下界、元i/beta/kを除いたN−3の数え上げ、
橋を一度だけ加えた厳密予算の含意を受理。DP最小経路の幾何実現を仮定しない。
全実占有チャートでのrank guard・群分割・hLoss/hChart/hBudget、共通hzeroが
残るので、一般の無条件GridSpanも公式除外もない。第23版W.2本文未照合。

## 固定BANDの無条件出口と公式更新（P35）

固定のUと原実行列Rの必要下三角は120/120行・7,260/7,260成分まで
両相受理。上側1,080物理成分を不要として残したまま、
`RectangularH3.BandCoordinate1522.grid_13_13_95_lower0027 :
GridSpan 13 13 95 135` を初めて無条件で得た。
純Strict2.731秒/3,187,204 KiB、独立3.528秒/2,771,612 KiB、許容3公理。
最後の群104–119はStrict2.995秒、独立3.569秒。受理済み行・旧各版は
再検証・変更していない。

`RectangularH3.Backwards107.official_after_fixed_band_0027 :
H3Exact ↔ Ends scopeAfterBand0027` を両相受理。
`scopeAfterBand0027 = afterHit scopeAfterD2SixEleven0005 fixedBandHit0027`、
`fixedBandHit0027 a b c` は a=b=13, 92≤c≤95。
幾何を同じ期待階数135の下位cへ輸送してValidを消費。
`band_live_p34_0027` と `band_hit_on_p34_is_right_0027` により
P34から新たに除外されたのは右端 (13,13,95) の1点で、4点ではない。
純Strict6.088秒/3,264,496 KiB、独立4.787秒/2,808,612 KiB、標準3公理。
P33から今回本当に減った右端は (6,11,43) と (13,13,95)。
最新根はP35。第2欠損はa=4の残り2点、G29/general G9/中央幾何は未完。
