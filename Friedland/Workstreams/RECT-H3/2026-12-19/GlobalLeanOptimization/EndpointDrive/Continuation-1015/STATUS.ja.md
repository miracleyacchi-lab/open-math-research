# 長方形H3：10:15 指示からの継続

基準コミット a3715976397b019def670ff2ec782719052c0f31。作業開始時の公式根は official_after_a17_third_and_case3a_two_odd_1000。第4版・統合稿・既合格成果は固定。通常 Lean 4.33.1、-M3350、独立 leanchecker、許容公理 propext / Classical.choice / Quot.sound。公式提出なし。担当は同一6体（各独立検証と実装を別に記録）。

## 新規公式除外

```lean
RectangularH3.Backwards107.official_after_third_wing_a17_fourth_1015 :
  H3Exact ↔ Ends scopeAfterThirdWingA17Fourth1015
```

a=17 の (b,c;R)=(52,70;452),(53,71;461),(54,72;469) は実幾何の無条件GridSpanまで合格し、直前の Scope と Cap に実際に属したことも検証。この定理は奇数側を含むD2除外・A17第三群・旧低欠損整数余裕・高欠損整数余裕を保持する。幾何厳格13.466秒／独立12.068秒、公式厳格4.584秒／独立4.253秒、公式RSS 3,376,468／2,937,768 KiB。標準3公理のみ。

## 高欠損Case 3a：公式統合は未合格

凍結済み Valid と幾何、DirectFour後の既合格公式同値は変更しない。既合格 DirectFour＋高欠損から、10:15基準の最新D2＋A17第三群と凍結Validの和への静的差分は追加215オブジェクト・96.411 MiB、旧ラッパー1件減。AllFour後と比較すると追加178件・85.156 MiB。これはオブジェクトの生容量であり実測RSSではない。ファイル別ハッシュ、推移的入力、A5の直接消費型を記録した。

- 小型の公式消費側・集約後段・切断順変更：afterHit_factor_1015, afterHit_swap_1015, afterHit_absorb_1015, official_add_valid_1015, official_add_aggregated_valid_1015 は厳格2.978秒・独立3.227秒・公理2.622秒。Capを弱めない。同じScopeの再構成は可能だが、これだけでは実証拠のimport和を縮小しない。
- 実際の最新D2＋A17第三群の消費側 official_high_after_d2_1015 は、凍結Validを与える3 import の小型ソースでも通常 -M3350 の interpreter メモリ例外、ピーク3,479,780 KiB。独立未実施、追加の数学的仮定なし。現在のA17第四群を含む最終根でも全高欠損を除外していない。
- DirectFourの次のA5検査：Thin Aから旧ThirdFiveActualCapacity103とThirdFiveGridAssembly103を除いても、実消費側はメモリ例外。Thin Bはさらに中間canonicalを省き、同じ実GridSpanのa=5,b≥40 rank-Fourを小さい入力で供給する。実消費・成果の区別は末尾と各receiptを参照。

## 小欠損

`case3a_f789_live_after_d2_1015` は (13,36,360),(13,38,375),(13,40,391) がD2を除外した直後の公式Scope・Capに属することを証明。厳格4.678秒／独立3.736秒／監査2.826秒。端点のGridSpanではない。

`case3a_integer_miss_tail_width_1015` は f>0、E=L+f、c≤C=⌊RL/E⌋で、j=C-c, d=(RL)%E, s=L%f として、整数余裕不成立 iff d<(R−C)s かつ j≤⌊((R−C)s−d−1)/(E−s)⌋。空の場合も明示。厳格2.625秒／独立3.177秒／監査2.278秒。対象は最新Scope・Capとの交差のみ。f=2再検証は停止。旧116モジュール、-M4600の全再走は行っていない。

## BAND / HIGHER / G29

個別のログとハッシュは以下の確定結果を参照。BANDのA全体、対の核完全性、実スライスの核復元は、局所係数や自由行の単位行列を与えただけでは確定しない。HIGHERの固定物理商での正しい微分式は可動Zの正則性・記録支配性仮定とは区別する。G29は同一の実行列・境界・Padéが共に合格した場合のみ時点を進める。

### 高欠損：細いB案の実消費は合格

```lean
RectangularH3.Backwards107.official_high_after_direct_four_a5_thinB_1015 :
  H3Exact ↔ Ends (afterHit
    (afterHit scopeAfterDirectFourBeforeAllFour0959 sharedSpineCase3aHighHit0848)
    thirdA5Ge40ThinHit1015)
```

ここで新しい hit は a=5, b≥40, c=a+b+1, rank-Four。これは凍結の高欠損Validを消費済みのDirectFour根に、実A5幾何を実際に足した無条件公式同値。旧A5容量・組立・canonicalラッパーは不要（置換差612,928 B、静的）。B案のA5局所証明は厳格3.335秒・独立5.687秒、peak 3,148,000 KiB。実消費は厳格2.840秒、独立4.333秒、公理監査2.885秒、ピーク3,446,816 KiB。同じ -M3350、標準3公理のみ。Thin A は3,434,056 KiBで interpreter メモリ例外、独立未実施。実際のimport順・経路の差を比較した。先のA5未達からは前進したが、この公式同値で b<40、a=4、最新A17とD2の依存を同時に消費してはいない。
