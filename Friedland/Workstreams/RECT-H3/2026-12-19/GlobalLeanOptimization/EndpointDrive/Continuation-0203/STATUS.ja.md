# 長方形H3 継続 0203

基準 73191222c631cd8597044b078b0ff930b8ce9ebf、研究ブランチのみ。
第4版・統合稿・論文第24版・既受理証拠を上書きしない。
最終目標は OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3。
本回では H3Exact 全域は未完、公式提出・PRなし。

## 無条件GridSpan と公式残存域の更新

- RectangularH3.G29OneTarget.grid_g29_literal0134 : GridSpan 25 47 75 608。
  全25受信先、原608ラベル、同じraw環、実商核と元の物理接列。
  Strict 2.763秒・独立3.762秒。旧テープは不要、再検証なし。
- RectangularH3.Backwards107.official_after_fixed_g29_0203 :
  H3Exact ↔ Ends scopeAfterG290203。
  scopeAfterG290203 := afterHit scopeAfterBand0027 fixedG29Hit0203。
  fixedG29Hit0203 a b c := a=25 ∧ b=47 ∧ c=75。
  P35で実際に生存する一点を追加除外した。Strict 5.915秒・独立6.300秒。
  propext / Classical.choice / Quot.sound のみ。
  詳細な測定とソース・ログ: Official/TYPE.ja.md、Cyclic/。

## 受理の意味

Lean 4.33.1、-j1 -M3350、warningAsError、厳格22秒、
独立leanchecker 17秒、単一共有ロック、MemAvailable 4,450,000 KiB。
条件付き定理、数値候補、strictのみ、ロック待ち、未実施は無条件出口に数えない。
純検証時間は待機イベントと別記。原SHAはACCEPTANCE.tsvおよび各laneの
receipt、オブジェクトはArchivesとARCHIVE-SHA256SUMS。

## 追加の累積切断と最終根

- RectangularH3.Packed5.GF5ShardF42566.exact_grid :
  GridSpan 4 25 66 (expected 4 25 66)、expected=71。
  固定配置Dの9入力すべてを両相受理し、末端Strict3.529秒・独立4.000秒。
- RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
  H3Exact ↔ Ends scopeAfterG29D2425660203。
  G29を保存し、(4,25,66)を追加で除外。Strict8.351秒・独立9.236秒。
  p37_second_remaining_0203 が最新Scope+Capの第2欠損を(4,27,72)だけに絞る。
  今回の無条件GridSpan 2点、実際の新規公式除外2点。H3Exact全域は未完。

## 中央 X.2／第三ギャップ

- X2Leading の literal_short_leading_projected_rank_0203 と
  literal_short_core_rank_0203 は元の (69) の列をそのまま切除後の第三商に写し、
  同じ (78) の副配送と合成する。短枝の仮定付き階数で、全受信先の同一点
  (77)、W′実制約と長枝・元η/θ/δの実復元は別に残る。
- Geometry はその H₀ の商次元δ、例外の全自由第三列の線形像と増分、
  通常群の全商被覆を結ぶ。§8.40の差商は式(71)の係数式、Hornerシフト、
  元の基本傾きの根まで両相受理。係数取出し選択は厳格のみ（独立側の
  Lagrange キャッシュ欠損）、終端の連鎖消去は未証明。
- Central は正規化商と実rawラベル作用、同所有者選択数の全自由第三列rank移送、
  H₀の8種と自由列の分母払いを供給。X2NativeFullFreeGeneric0203 は既受理の
  generic_relative_rank_on_guard_0113 に移送を渡すが、同一原配置の全局所核条件・
  genuine Guard・商への多項式行列の実読戻しは未供給。Radoは再証明せず、
  完全な実Hall条件と元接列への戻しが揃うまではX.3/X.4大量算術に進まない。
- G9は元occupied chartから hBook を供給し、普通枝の原座標射影へ接続。
  singleton非平坦域の費用下界、one-star、G2元3条件の有限チャートが受理。
  全階数の厳密hBudget、第四条件・radical枝、共有橋を一度だけ数える同一点join、
  g9PhysicalZeroMatrix2342 の実全射 hzero が残る。新規一般G9切断なし。

## 残る第2欠損の再開位置

(4,27,72;77)では凍結0134の同一元データを使って11データ片、
Data/Config、C0、C1分割0〜7まで厳格・独立を確認。
次はC1分割8〜9、集約、以降の必要なC/Pから同じDの9入力へ。
GF5.ValidやGridSpanは未供給。原ログは General42772 および
Archives/General42772-0203.tar.gz。新しい公式consumerのソースは
Official/Pending/OfficialD242772AfterP370203.lean。未検証として保持。
