# 長方形H3・2026-12-22 13:00 JST 継続
基準 `2070fac8ccb233d84bc01609b6283b2de4157375`。第4版・統合稿・V24・既受理物を固定。CI・公式提出・PRは未実施。
現行根 `RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 : H3Exact ↔ Ends scopeAfterG29D2425660203`（P37）。**新規の公式除外0件。**

## 最優先の公式接続
- `RectangularH3.Backwards107.valid_d2_or_g9_even_wide_1300 : Valid d2OrG9EvenWideHit1300`。D2と前回完成のG9偶数純広幅の幾何証人を、P37と同じ薄いCoverageで実際に消費し、厳格・独立・公理監査済み。旧G9のCoverageとP37のCoverageは別SHAだったため、既受理のG9幾何を再走せず、別名の末端証人を一貫した環境で独立検証。観測可能なP37重複58モジュールでSHA差0（欠けた先に対する主張ではない）。
- `afterHit_twice_swap1300` と `after_d2_and_g9_eq_union1300`。各語順の `afterHit` は厳密に同じScopeで、元の `Cap P` を保持。定義・期待階数・座標順の変更なし。結合証人の実測：厳格3.614秒、監査3.075秒、独立7.932秒。原P38の `valid_fixed_d2_42772_0203` は前回の別閉包で受理済みだが、本体の公式同値と第2欠損層空性は未起動。
- 累積候補 `OfficialReplay/Pending/OfficialAfterD2AndG9EvenWide1300.lean` は原P38を直接importし、追加Capを要求しない。原P38のソースを上書きしていない。P37の完全閉包が未供給のため、候補の厳格・独立は未起動。実際の新規除外・件数を数えない。
- 最新Scope/Capは `Ends P := ∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)`。G9の算術候補をP37のlive点と断定しない。D2とG9の幾何再走はなし。

## P37/P38の原閉包と別配線
- 原ルートの未復元先端は17件のまま。原 `ThirdFiniteOverlapRecovered` を旧分類器の記録と同じバイトで取得したが、17件の下にあるため直接先端の減少には数えない。区別と全PINは `OfficialReplay/Recovery/CUSTODY.ja.md`。5つの以前の厳密Schubert、HigherT0ProjectedCells0925、原P38のソースSHAを固定。
- 387下流：A19B0の4分割8行を再計算なしで結合。A29B0の歴史バイト2件を復元（片方は今回のK停止と旧K受理を区別）、結合宣言は新しい厳格・独立を通過。残り14トップ・101行。全387の集約・分類器・公式cutは未起動。
- 別配線：旧FiveCorePhysicalPairFiniteを持ち込まず、元の正方小行列から本行列の全射を直接証明。旧FiveCoreReserveProductIndependenceを再探索せず、同じ補償式・射影による独立性と次元から新しい補題を作り、実消費した記録・JoinedKernelを受理。汎用のContactOpenを用いて、EdgeAffineTable、EdgeLiteralReadback、HeightSlotsを含む新たな依存境界も受理。原SHAを置換していない。最終公式根の閉包全体を受理したとは言わない。
- 原・別配線の両方の一括再構築は行わない。原経路は固定証拠の小さい回収、欠落の大きい区間では不要importを切った別配線を継続。どちらが最終的に短いかは、原387・A16根・Case3a消費と新HIGHER中間供給が揃うまで未確定。

## 中央X.2とG9残枝
- 中央：元pnラベルでの次銀行実現、元ラベル・未使用標点の保護、同一点における全銀行ピボット、物理P/Qの分母付き読戻し、元の補償多項式への実供給を受理。零carryの局所ランクを保つ。固定H0のeligibleラベル外を保つ所有者別置換と長枝の左核漸化式も受理。
- 残る中央の主要義務は、元のW/W′/WC、D*、同一P/Q、固定ピボットを保つ共通の制約付きチャートに全所有者を置くこと。そのチャート上の実hInv・全Hall、全通常・番号・carry・例外の同時非零と、同じ M,d,L の `h0/hRead` は未供給。690,042,704件の個別列挙は未起動。長枝・正次元・w=0・r=0は別。
- G9は偶数費用・純広幅の完成枝を固定。奇数の実stock容量と全体候補、P/Q元商の局所読戻しの進捗は受理索引に記録。奇数の全bin、混合・対・小t・非完全単独は元物理HLocalおよび同じ原rawの接続が残る。追加枝の無条件GridSpanや公式切断なし。
- 13枝の残存は `Audit/P37-RESIDUAL-13-1300.ja.md`。中央/G9だけで全域としない。古いCENTERED候補(25,76,157)はソースのみ、52不足モジュールで受理・live未確認。旧Pencil/Spare/BoundaryMatchingとCenter七幅は過去の祖先切断を保持。
- CI：管理権限・課金条件は確認できず未起動。設定変更、有料runner、artifact/cache書込み、main mergeなし。

厳格22秒・独立17秒、Lean4.33.1 / 固定Mathlib / -j1 -M3350 warningAsError、単一共有ロック・MemAvailable 4,450,000 KiB、propext/Classical.choice/Quot.soundのみ。検証記録 `METRICS.tsv`、SHA `SHA256SUMS`、未受理と資源停止は `Operations/TICKET-STATUS.json`。

### 最終監査の補足
- `g9_even_wide_deficit_gt_second_1300` は既受理G9 Hitから `L+2 < deficit` を導く。G9先行でも第2欠損層のP37入力と祖先Capは同値。並び替えと互いの幾何使用は受理、公式根への適用は未起動。
- 原Case3a周辺では FirstBatchVandermonde、FixedPSpectrum、ThirdReducedSingleCentre が原SHAに一致し再検証済み。この3件は未復元先端の下に位置する。A29の旧受理物を番外証拠として扱い、現在のKタイムアウトと分離。
- `RectangularH3.X2.actual_rado_one_minor1300` は、同じ正規化行の固定H0・実ラベルにおいて必要なHall下界からRado選択を得る実消費器。全所有者が共通制約付き原raw上でその下界を満たす証明ではない。
- `RectangularH3.ThirdG9.g9_odd_wide_normal_original_schedule1034` が元ラベル上の実配分として厳格4.457秒・監査3.558秒・独立8.386秒で受理。条件は純広幅の奇数費用・偶数個の通常bin。異なる二方向のP/Q元商は個別に受理したが、全binの実局所全射・同じ原rawの共通点・GridSpanは未供給。

### 最終稼働記録
新受理44件（達成率ではない）。相別合計：厳格160.537秒・名前付き公理監査106.869秒・独立261.710秒。受理相の最大RSSは3,223,256／3,184,324／2,790,476 KiB。取得待ちイベント計3.765秒、ガード保持計768.575秒、最初と最後の記録の壁時計784.261秒。45未開始、23試行未受理、13事前票不一致等を別記して停止・ドレイン。A29旧受理バイトの再利用は新規のK再合格として計上していない。
奇数G9のP/Q双方について、与えた原テストから正規化核を得る宣言まで受理。原テスト全体の消滅・特殊ドナーを含む実配置全射は未証明。中央の同じρを復元する案は非公開定理参照の型エラーで、共通ρの新受理ではない。
