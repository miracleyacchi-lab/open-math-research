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

BANDの前回cutoff直後の3件を原証跡から採取。窓0の実A行10全30列、窓1のスライス4行11全34列を合成した。今回の追加証拠として実Aの行8列1–7、初期実スライス0–2の既合格行0・1の同一配置への結合、窓1のスライス3・4の自由座標200成分とその結合を厳格・独立で検証した。`BandWindow1FreshFreeIdentity1015` は厳格3.267秒・独立3.139秒。残る hA は412成分（行8列8–29、行9全列、行12–23全列）。`pair_actual_reconstruction_iff1015` は hPair が文字どおりの対行列AN=0と実先頭135列の単射性に同値であることを厳格2.972秒・独立3.123秒で確認。既合格のANは対の(0,0)だけで、他の4,589成分と単射性が残る。hKの窓1自由座標仮定 hF は埋まったが、各A/AN/LAの実照合 hA/hN/hL は別であり、無条件窓間搬送は未成立。保存窓0のAN・逆行列・左下135成分は再検証しない。

HIGHERは同じ物理商における `higher_literal_border_first_jet1015`（厳格5.363秒・独立3.060秒）、`higher_actual_word_flag_first_jet1015`（4.036秒・2.987秒）を検証。実入力としてhMとhMXを要求し、固定Zから一般の可動Zを仮定しない。平方根の無割引分枝では `higher_sqrt_forces_proper_support1015` と `higher_sqrt_actual_flag_eq_support1015`（2.272秒・2.852秒）によりE<cを証明し、元の真正接触のproper-support同一性からZ=Pを供給できる。独立な可動Zの証明はそこで不要だが、正規化された実記録の支配性・運動コスト・真正接触の下界とファイバー次元は未供給。一般cosetへの結論、HIGHERの無条件GridSpanとは数えない。

G29の360→392は22/22、実行列境界・Padéの一致まで検証した。`first_three_hundred_ninety_two_actual_joined` は厳格2.931秒／独立3.823秒、`packed_prefix392_physical` は2.598秒／3.879秒。窓全体は厳格123.716秒／独立99.170秒、ロック待機349.863秒／保持231.776秒、ピーク3,301,020／2,846,684 KiB。16秒watchdogがRows832で終了表示の記録だけを切った。元の厳格・独立終了0、source stamp、残存する同一オブジェクトをハッシュ照合して採取し、再実行せず。第一行列に残るのは i=392,…,2081 の1,690件の物理モーメント一致（32刻み53窓相当）。非特異性は依然として末尾一致を仮定する。34/38は固定。392→424は受理済み状態から生成0.266秒、未検証。密PLU・旧右バンク・独立冪は停止のまま。

### 小欠損代表 (13,40,391;460) の実配置

一つの巨大なJacobianではなく、23ブロックに同じ物理チャートを使い、10配色の18×18行列だけを調べる実証ルートを構成した。`RectangularH3.Case3aD9.scaled_read` で全係数の実複素Cauchy読戻しを確認（厳格5.241秒／独立5.199秒）。最初の配色 `scaled_injective0` は決定論的な mod 101 証明書で厳格5.177秒／独立4.980秒・標準3公理。全10色の単一モジュール照合は、V2でカーネルメモリ上限、V3でinterpreter例外（ピーク3,432,076 KiB）。いずれも独立未実施、数学的反例ではない。色1–9は分離して未検証、GridSpanと公式除外は未合格。再生成器、固定データ、失敗ログを保存し、合格した色0と同じ係数の再検証は不要。

最終追補：`RectangularH3.Case3aD9.grid_13_40_391_of_scaled_1015 (hI : ∀ g : G, Function.Injective (scaled g).mulVec) : GridSpan 13 40 391 460` が厳格・独立に合格。実配置23ブロックの消費側はこの単射性条件だけを要求し、色0は合格済み。残り色1–9を分割検証してこの条件を供給し、固定ランク射影と公式消費側を通すまで無条件GridSpanではない。以前のPending/D9にある写しは旧段階であり、Verified/D9の新しいsource・receiptを優先する。
