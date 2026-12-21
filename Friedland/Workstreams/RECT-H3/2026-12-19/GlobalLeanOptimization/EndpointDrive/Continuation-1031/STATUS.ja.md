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

### モジュール境界の再調査
最新A17第四群＋高欠損の和集合には、旧方式998、現行module方式4,749。DirectFour＋高欠損に比べ、旧方式216件（103,283,200 B）と現行1件が追加、既使用の11,144 Bのラッパー1件が不要。通常のstock Leanでは旧方式は推移importを全読み込みし、moduleは旧方式を直接 import できない。従って薄いラッパーで既合格証明を共有するだけでは、現構成の全域合成を上限内にする根拠にならない。安全な公開/非公開module境界の移行なら実依存全体と独立検証まで設計し直す必要があり、このターンでは既合格モジュールを変更・再生していない。A17 Part04は最新Scope上の確定を先に行うソースを保存したが、待機中にguard exit75、Lean未起動。幾何も公式除外も未検証。

## BAND
行8列8–10の実係数を厳格12.360秒・独立7.734秒で追加。従来の412から409係数が未確認（行8列11–29、行9の30列、行12–23の360係数）。hK0の実スライス0/1/2の自由座標は各100成分を結合まで合格。hPairの残り4,589係数と先頭135列の実単射性、実hKのA/AN/LAが残る。既合格の保存窓0核・左下135成分は再生せず。巨大な対消滅の総当たりは起動せず、共通疎積の源コードは未検証として分離した。正式な無条件窓間搬送はまだない。

## G29
392→424の同一物理行列・境界・Padéは22/22合格。厳格126.828秒・独立98.554秒、共有ロック待機259.379秒・保持263.422秒（入れ子を除く）。短グループ4件で後半行の最初の厳格合格に独立終了ログがなく、そこでは合格に数えていない。後続の普通のガード付き実行で両方の合格を確認。第一行列の残りは424–2081の1,658モーメント（32時点で52窓相当）、非特異性未達、34/38。456は受理された424から生成0.228秒、未検証。今後用のstrict中間ハッシュ案は提案のみであり、この回のガード・ランナーは変更しなかった。

## D9：物理終点と同じランクの区間は無条件
色0を再検証せず、色1–9を独立した小モジュールで厳格・独立検証し、既合格の実23ブロックを消費した。
```lean
RectangularH3.Case3aD9.grid_13_40_391_1015 : GridSpan 13 40 391 460
RectangularH3.Backwards107.case3a_d9_grid_384_through_391_1031 {c : ℕ}
  (hl : 384 ≤ c) (hu : c ≤ 391) : GridSpan 13 40 c (expected 13 40 c)
```
前者の合成は厳格2.212秒・独立3.176秒、後者の区間輸送/Validは厳格2.631秒・独立4.478秒、標準3公理。rank=460の正確な条件もこの区間。
最新A17第四群の消費側は、3 importでinterpreter OOM（3,505,632 KiB）、Scopeの記録を外した2 importでもinterpreter OOM（3,462,156 KiB）。独立未実施。D9の無条件GridSpan・区間Validは受理済みだが、この段階では最新公式根からの除外ではない。2 importのD9増分は15旧式object・9,698,184 B、うち実終点までの13objectは8,738,272 B。Scope+Cap参照を同居させると更に4object・826,712 B（静的）。メモリ上限・公理基準を引き上げていない。

### 最新根へのD9の実合成：最終追補
```lean
RectangularH3.Backwards107.official_after_a17_fourth_and_case3a_d9_1031 :
  H3Exact ↔ Ends scopeAfterCase3aD9A17Fourth1031
```
**最新のA17第四群を保持したD9公式消費側まで合格した。** 実際に合格したA17FourthのLEAN_PATH順を固定し、D9固有の入力を追加。二つのSixOne名前についてBANDの旧Mathlib.Tactic版を先に拾っていた誤りを正し、既合格のSixOne overlayを変更せずに採用した。旧順の推移ヘッダは759件多かった（静的）。訂正後の厳格3.240秒・ピーク3,331,864 KiB、独立3.605秒・2,917,936 KiB、標準3公理。新規公式cutは a=13、b=40、c≤391、expected=460（c=384–391と同値）の実際の残存部分。これ以前のA17、D2等は保持する。同じ変更を高欠損の最新根に合格させたという意味ではない。

別モジュールの `Case3aD9LatestLive1031` も厳格3.041・独立3.597秒で合格。c=391が直前のA17第四群根でLive/CapでありD9 cutで実際に除外されること、D7 (13,36,360)・D8 (13,38,375) がD9の切断後も残ることを独立検証した。

### 今回の最終公式根：D9とA17第五群
```lean
RectangularH3.Backwards107.official_after_third_wing_a17_fifth_d9_1031 :
  H3Exact ↔ Ends scopeAfterThirdWingA17FifthD91031
```
D9後の実Scope/CapからA17の (17,55,73;478),(17,56,74;486),(17,57,75;495) を正式に除外。まず直前A17第四群で3件のLive/Capを厳格5.441秒／独立4.634秒で確認し、実配置を13.638秒／14.295秒で検証。D9側のa=13と交差しない証明でLive/Capを移し、実幾何・D9との最新公式合成を厳格4.156秒・独立4.253秒、RSS 3,337,096／2,918,712 KiBで合格させた。標準3公理のみ。A17第四群、D2全域および既合格切断、D9の区間を保持する。高欠損全域の最新公式合成は未完。
