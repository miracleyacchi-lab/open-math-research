# 長方形 H3 研究継続 (2026-12-21 11:59)

基準 SHA: d98d5bca74e264baefe716c976a7c7f5c1b2b43d。
現公式根は RectangularH3.Backwards107.official_after_a17_fifth_d9_and_d7_1104 :
H3Exact ↔ Ends scopeAfterA17FifthD9AndD71104 のまま。既合格第4版・統合稿・D2/D7/D9・A17第五群・SIX_ONE・387・Matching・Pencil/Spare・高欠損 Valid は凍結。
公式提出なし。新規の無条件 GridSpan／公式除外はなし。

標準 Lean 4.33.1 -j1 -M3350 -DwarningAsError=true と独立 leanchecker -v。
受理宣言は propext、Classical.choice、Quot.sound のみ。
Verified には strict と独立が両方通ったソースのみ記録。
数値的・生成のみ・未受理の候補と厳格失敗を Pending または Diagnostic、Replay に明示。
各系列の exact argv・入力ピン・原ログは検証ソースと併記。
既合格の証跡は再検算せず再利用した。

## 高欠損：同型の軽量化

- `RectangularH3.SharedSpine.polynomial_image_proper_of_card_lt_monomial_count`：
  有限単項式の個数で像の線形従属を示す。Strict 2.186 s (2,256,580 KiB)、
  独立 2.452 s (1,943,964 KiB)。旧の超越基底に依存しない。
  実Schubert入口 `SharedSpineSchubertIncidenceLight1159` も
  strict 6.168 s (2,460,876 KiB)、独立 3.025 s (2,094,776 KiB)。
- `RectangularH3.SharedSpine.fixedP_simple_shift_eigenbasis_light1159`：
  元と同じシフト行列の特性根で行列式ゼロを使い固有ベクトルを取る。
  Strict 2.195 s、独立 2.691 s。
  実分母降下 `fixedP_descend_admissible_numerator_light1159`：
  strict 2.056 s、独立 4.139 s。個別実行のRSSは未採取。
- `RectangularH3.SharedSpine.lightSylvester_det_ne_zero_iff1159`：
  有界次数の係数写像の核と互いに素性を直接比較する。
  モニック f と非零 g に対し、係数行列の det≠0 ↔ IsCoprime f g。
  strict 4.018 s、独立 2.970 s。係数写像の map も受理。
- 候補を三つとも差し替えた場合の推移的ソースヘッダ見積りは 5,779→5,749。
  消える31モジュールのキャッシュ総量 27,674,312 B、新規補助1。RSS差ではない。
  実際の最新公式根に対する合成は未受理。元と同じ閉包のOOM再走なし。
  `Pending/HighRelinkCandidate` に独立した再リンク用入力とハッシュ。
  `Replay/High` の再生スクリプトは古い凍結オブジェクトを上書きしない。

## D8：物理数値への接続

同一 N、実 436 番標点、同じ `readRow` のまま、選択腕の各列を
元の巨大表からまず幅57の局所語へ読み戻し、積の受理はこの小さな
リテラル・桁幅・モジュラー復元だけで行う。
全部の hArm、fresh373/fresh374、B60同一尾ブロックと、
437物理ペア・375スライス・62窓全体の証明は別。無条件D8なし。
他の係数手段を既合格と取り違えない。

## BAND、HIGHER、G9

- BAND: 実 `Ax=0` の全解が保存 N から復元されることと、完全な核同値は区別。
  `kernel_reconstruct_of_normalized_table1200` は同じ実A上の
  `L*A=[I|-N_top]` と `N_free=I` から片向き復元。L可逆は不要。
  全核同値には逆包含が別問題。選択物理ピボット＋AN と三角積の消費も両検証。
  pilot と D8 の係数行列は同一ではない。pilot 全体の実核証明／GridSpan 未受理。
- HIGHER: 真正な same-raw atlas と初期ブロック固定を意識した局所消費を受理。
  元の全ラベルの実配置でテストSchubert多項式を非零にする証人 hU は数学的未供給。
  正規化を独立に選んで合成する主張ではない。元の固定純積基底と同じ raw 空間が必要。
- G9/G2: 実4行の右のみ、左のみ、両根基で、制約写像の正確な核と像の全射を検証。
  一般G9の特殊ファイバー階数と、元の全ロスターの実接行列への移送は未供給。

### 追加して受理した軽量スペクトルガード

`RectangularH3.SharedSpine.fixedP_simultaneous_simple_spectrum_light1159` は
Sylvester 係数写像を実行列の特性多項式に適用して評価・非零同値を供給。
strict 2.238 s、独立 2.689 s、標準3公理。個別RSSは未採取。
零次元も恒等多項式として扱う。元と同じ点・同じシフト行列の単純スペクトルを
要求しており、その条件を削っていない。再リンク候補34モジュールは別パック。

### BAND/G9 の確定寸法

BAND pilot で保存因子の三角積を点検する候補は非零項828,239、
融合逆積候補は最大3,073,434項（数値・項数であって実測の高速化ではない）。
対行列を物理的に証明する帯・三角因子は未受理。
D8の別局所4語試験は strict interpreter OOM 4.913 s / 3,431,712 KiB、独立未実施。
受理したD8終端の列照合とは別実験。

G2 右根基层の制約の値域次元は rank(F.flip)+1。
`RectangularH3.ThirdG9.g2_right_radical_range_finrank` は
strict 3.185 s / 2,291,468 KiB、独立 2.978 s / 1,977,688 KiB、標準3公理。
一般G9の余次元全体へ無証明で拡張しない。

## 最終チェックポイント追記

- 高欠損：新Sylvesterを実スペクトルと同名の実admissible-center消費側へ伝播。
  `Verified/HighCenter/SharedSpineFixedPAdmissibleCenterRelink1159.lean` strict 6.222秒、
  独立4.383秒、標準3公理。残る隔離再リンク閉包と最新公式根の実測・検証は未実施。
- D8：終端 `terminalArm0_local`〜`terminalArm5_local`、原実行列の6/11行、342/627係数が受理。
  元表の局所語と数値パックの接続は行0〜6。20モジュールの受理ソース・証跡。
  受理封印SHA-256: 56996806cdf40716e92bbfa2070f27ba356d2be043997a9c0df3406dcf2912de。
- G29：520時点まで同一物理行列・境界状態・Padéが22/22受理。
  Actual520Joined strict 3.244秒／独立4.146秒、Prefix520 2.981秒／4.496秒。
  集計strict 132.225秒／独立101.762秒、RSSピーク3,305,664／2,853,276 KiB。
  共有ガード待483.985秒／保持293.144秒（重複なし）、総壁約787秒。
  34/38ブロック、第一残差の必要モーメント残1,562（32段49窓相当）。
  552は生成のみ。observerの一般式 `shiftedPackedDot_eq_range` は strict 0.604秒／
  独立1.922秒・propext/Quot.sound。552の実データ速度、置換の採用、新しい物理一致は未検証。
  520封印SHA-256: cf03dd9900755f0bd61919e6e3a0f0bd223a862221910616da5b7df892e7485f。
  552生成封印SHA-256: cff5b2a8e9a38fe5970cde51a0e9f08e8c55b3684a20deecc74b0af0482fd237。
