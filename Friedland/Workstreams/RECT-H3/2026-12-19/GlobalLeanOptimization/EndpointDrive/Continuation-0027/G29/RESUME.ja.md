# G29 0027 — 実受信先0の同一原標点
前回0005受理物、旧G29 1192両相受理と1224生成のみを固定・再検証なし。今回の最新公式根に新規G29除外を加えるのは、同一全25実射影のhTailが合格したときだけ。

新規受理の正式目録は ACCEPTANCE.tsv。ZeroPlan は受信先0の元補完を donor×座標から抽出し、元 Fin M 上に単射かつ fillerLiteral0 の実列として読む。予約表も同じ donor・局所ラベル・座標を維持。RawBanks は凍結した逆巡回24ドナーを全物理Yバンクに戻し、受信先自身のYは元の標準初期Yを使用。その後は lane4 の既受理 nativeRawBanks0005 を消費する。

依存順：
1. ZeroPlan→ZeroBudget（全26座標の23列をdonor別に分割、逆巡回 prefixの列数）→ZeroPackage（実切詰め核・元ラベル予約・元補完の独立性を結合して受信先0の座標製品を全射に）。各モジュールの dual receipt を独立に確認。
2. NativeZQuotient、ZeroLocations、RawBanks→ZeroRawSeed。実Y/Zの頭部kernel等式、元 Fin608の選択表の射影座標をこの単一実tから供給。
3. PhysicalTailRead は lane4 の正規 local-pivot/cofactor/kernelframe を消費し、補助座標ではなく実Completion列へ戻す。ReverseMembership/PlacedCoordinates/CompletedSpan の三分割は、旧0005の一括テンソルspanが strict22秒で停止した診断に対応。旧失敗一括は再走していない。
4. ZeroProjected の receiver_zero_native_projected0005 は双方の真の商P/Qのkernel一致と onto、および canonical cyclicProjectedCompletion0005 の受信先0の全射を結論する。g0の真のrank receipt・全受信先hTail・無条件GridSpan・公式除外は別。各段が未受理ならソースのみと明示する。

規約：一つの共有ロック、Lean4.33.1 -j1 -M3350、strict22/独立17、MemAvailable≥4450000KiB、公理規律を維持。小さなreadbackのみ同一guardの既存型の最大41秒バッチ、leafごとのstrict/K上限を維持し、途中で資源不足または締切なら未受理だけを残す。READBACK-LEASES.log は実保持時間。BAND担当の00:34–36共有guard優先の間は新規Leaseなし、既存検証を無断停止しない。最終新規開始は00:40以前。

00:38時点の追加記録：`budget_partition_0027` と実 `recv0_full_budget`・`recv0_demand_head_zero`、原位置 `zeroReserveLocation_read2342` / `zeroFillerLocation_read2342`、正しい `native_z_placement_exact_quotient`、逆巡回の実列span帰属 `reverse_final_membership0005` は両相合格。逆巡回prefixの最後の算術モジュールは具体表を展開する旧経路でstrict22秒停止（K未実施）したので、原データを展開しない任意の関数 f の `PrefixBudgetCore`へ分けた。ZeroPackageを実係数適格だけに絞り、最終座標全射の実消費は ZeroCoordinateWitness に分離。

00:39 凍結注記：PrefixBudgetCore も strict 22.052 秒（exit 124、RSS 1,698,528 KiB）で停止、独立未実施。まず各命題の `omega` 呼出しを局所的な `Nat.sub` 算術へ縮め、再帰定義の展開を避ける必要がある。ZeroRawSeed の試行は CyclicPhysicalRaw2342 の有効な旧ディレクトリが search path に無い環境エラー。確認済みの 2342/Cyclic/obj を 0027 と 0005 の後ろへ追加した。修正後の同モジュールは未再検証。PlacedCoordinates/CompletedSpan は未開始。CyclicDonorTailRead0005 は lane 4 で両相合格し、PhysicalTailRead を最終ガードへ一度だけ投入した。合否は個別ログ・ACCEPTANCE.tsvのみで判定。現時点で receiver 0 実全射、G29 GridSpan、公式除外を数えない。

00:40 の最終確定：PhysicalTailRead のガード既存試行は CyclicCommonMatrix2342 の旧検索順による import 不足（strict 0.911秒、K未実施）。2342/Cyclic/obj を追加した修正版は新規開始締切までに入れず、再検証していない。既存の Script は締切により終了、走行中の lane 3 検証なし。次回はこの修正後の native RawSeed と PhysicalTailRead を個別確認し、実位置・budget・元列span の残三枝へ。
