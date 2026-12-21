# 長方形H3：10:31 指示からの継続

基準 b7804e743dc7f8bf3b246370710fcbc7754ac3c7、開始時の公式残存根 official_after_third_wing_a17_fourth_1015。既合格D2、A17第四群、SIX_ONE、387、Matching/Pencil/Spare等は再検証しない。固定 Lean 4.33.1、-M3350、独立 leanchecker、許容公理 propext / Classical.choice / Quot.sound。公式提出なし。

## 高欠損Case 3a

凍結高欠損を消費しているDirectFourの系列に、前回のA5≥40を保ちながら29≤b<40を追加した。
```lean
RectangularH3.Backwards107.official_high_after_direct_four_a5_ge29_thin_1031 :
  H3Exact ↔ Ends
    (afterHit (afterHit scopeAfterDirectFourBeforeAllFour0959
      sharedSpineCase3aHighHit0848) thirdA5Ge29ThinHit1031)
```
hitは a=5, b≥29, c=a+b+1, rank-Four。実公式消費側の厳格3.626秒、独立4.530秒、公理2.674秒、ピーク3,444,716 KiB、標準3公理。局所A5枝は厳格7.362・独立9.573・監査2.373秒。名前にPending1015が含まれるが今回のreceiptがこの版を受理した。A5は最新根では既除外であり、最新根から別に新規除外とは数えない。
最新のA17第四群/D2根と凍結Validだけの実消費側 OfficialHighAfterA17FourthAndD21031 は標準 -M3350 interpreter メモリ例外、ピーク3,478,128 KiB、独立未実施。追加の数学的仮定ではなく資源障害。A17第四群＋高欠損の静的差分、wrapper削減の上界、stock Lean のmodule境界を別資料に記録。wrapperを追加するだけでは既存旧式importの和集合を消せない。

## D7 / D8

D7の実係数、mark_outside、実Gale結合を構築した。18個の実ブロック、8色。選択前サイズは21×20、21×21を5、18×18を2。Pythonでmod101の正確な逆積を再現したが、色のLean証明はまだ未検証。チャートの scaled_read は厳格6.538秒・独立6.638秒、合成は厳格3.026秒・独立3.177秒、標準3公理。
```lean
RectangularH3.Case3aD7.grid_13_36_360_of_scaled_1031
  (hI : ∀ g : G, Function.Injective (scaled g).mulVec) :
  GridSpan 13 36 360 414
```
つまり有効な証明済み消費側だが、無条件GridSpan・公式除外ではない。
D8 (13,38,375;437) は直接の非重複AxisGraphブロック型だけでは最大372 ownerで375に不足。これは配置族の限定的障害。保存済み実BAND算法でこの単一入力を再現し、mod1009でseed1, lag0、最大局所56列、全3,000変数を消去（0.073秒）。実物理ペア・行列・窓をLeanへ読む証明は未実施で、D8の公式除外ではない。

## HIGHER

平方根・無割引分枝では、既存の真正接触と単純な静的Schubertで得られるFormula4のスカラー不等式が成立不能だと証明した。`RectangularH3.LowDeficit.higher_sqrt_static_formula4_excluded1031` は厳格6.024秒・独立3.413秒、標準3公理。したがってこの経路には独立可動Zの微分や追加の支持運動課金が不要。残る実記録支配性、同一実点の真正接触・静的Schubert入力まで供給したという主張ではない。無条件GridSpanなし。
