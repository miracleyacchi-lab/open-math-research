# U2 第7段：既存定理の網羅的再利用（Claude、2026-12-31）

起点は b0c567be（第6段）です。指示どおり、第6.110節と第8章の再構築は保留しました。代わりに、Lean 環境にある既存定理を型の段階から網羅的に調べ、そのまま使える定理で残余を縮めました。

## 1. 成果（すべて追加仮定なし・公理3種のみ）

| 定理 | 型 | 検査 |
|---|---|---|
| `RectangularH3.ClaudeU2.r1327` | `secondPort1113 (after1267 S) ↔ secondPort1113 (after1327 S)` | 厳格コンパイル rc=0、leanchecker rc=0（29秒）、`#print axioms` = propext, Classical.choice, Quot.sound |
| `RectangularH3.ClaudeU2.gridAuto` | `Strict a b c → bandAuto a b c → GridSpan a b c (expected a b c)` | 同上（ClaudeR1327） |
| `RectangularH3.ClaudeU2.r1328` | `secondPort1113 (after1267 S) ↔ secondPort1113 (after1328 S)` | 厳格コンパイル rc=0、leanchecker rc=0（7秒）、公理3種のみ |
| `RectangularH3.ClaudeChart.grid` | `Strict a b c → ClaudeChart.Chart a b c → GridSpan a b c (expected a b c)` | main 系統で厳格コンパイル rc=0（111秒）、leanchecker rc=0。JoinedClaudeF に移送（MISMATCH 0） |
| `RectangularH3.ClaudeAuto.MDk / MGk`（k=1..294） | `MDk a b c := ∃ データ, 仮定` と `Strict a b c → MDk a b c → GridSpan …` | AutoMain、厳格コンパイル rc=0（265秒）。移送時に addDeclCore(doCheck=true) で再検査 |

定義：`after1327 S := rest1160 bandAuto (after1326 S)`、`after1328 S := rest1160 ClaudeChart.Chart (after1327 S)`。
独立検査（leanchecker -v、rc=0、replaying あり、error/sorryAx/warning/ofReduce/trustCompiler なし）：AutoMain 9秒、ClaudeChart 12秒、JoinedClaudeE 1804秒、JoinedClaudeF 10秒、ClaudeR1327 29秒、ClaudeR1328 7秒。AutoL（env65 の吸収 222 件）は移送も検査もしておらず、r1328 では使っていません。`bandAuto` は、移送できた 267 個の `ClaudeAuto.MDk` の論理和です。

## 2. 方法：既存定理の自動吸収（AutoGen.lean）

1. **全 olean の走査**（tools/Scan.lean）
   - 対象：main・small 系統の全パスと p38b にある 12,518 個の olean。
   - 結論が `GridSpan` の定理は 3,718 件、名前の重複を除くと 2,943 件です。
   - そのうち結論が `GridSpan a b c (expected a b c)` の形のものは 1,345 件です（tables/scan.tsv）。
2. **吸収**（AutoGen.lean、メタプログラム）
   - 各定理 `∀ 束縛, GridSpan a b c (expected a b c)` について、述語 `D a b c := ∃ データ束縛, 命題仮定の連言` を作ります（`Strict a b c` は除く）。
   - 次に、`Strict → D → GridSpan` の証明項を `Exists.elim` と `And` の射影だけで直接組み、`addDecl` でカーネル検査を通します。
   - 証明項の中身は元の定理を適用するだけです。外部計算は使っていません。
   - 吸収数：
     - AutoMain（main 系統の import 範囲）：294 件。表は tables/absorbed_main.md（元定理の完全修飾名・モジュール・正確な型）です。
     - AutoL（env65 の 349 モジュール）：さらに 222 件（tables/L.items）。
3. **移送**（join/ClaudeJoinE.lean、JoinedClaudeD の上）
   - 依存閉包の新規宣言数が 1000 以下の 271 件を、addDeclCore(doCheck=true) で移送しました。
   - 結果：267 件成功、MISMATCH 0、所要 2704 秒。
   - 4 件は private 名の重複でスキップしました（tables/skippedE.txt）。

## 3. 最終命題の展開と5分類

`secondPort1113 S` = `RootPortSecond198 S` は次の形です。

- 前提：`Strict a b c`、`ScopeRankTopGuard0711 S a b c`、`deficit ≤ 3b`、`L+5 ≤ c`。
- 否定ヒット12個：band91Hit0013, fiveGap5SevenHit1338, halfRemainderHit1520, evenTwoRowSlackHit1520, oddTwoRowSlackHit1550, unitRemainderHit1550, partialRemainderHit2101, freePeriodRemainderHit2135, twoSlotPeriodHit2135, hybridRowPeriodHit2135, arbitraryColourPlanHit2135, effectiveFloorRawPeriodHit560185。
- `CurrentP71.hard`。
- 結論：`GridSpan a b c (expected a b c)`。

以下、E = deficit、d = E − L とします。表は国勢調査の上界モデル（第5段 census、b<400 (a≤11)、b<120 (a≥12)）での件数で、「元 → 残り」の順です。上界であって実際の未証明件数ではありません。12個の否定ヒットなどは未実装なので、実際の残りはこれより少ないです。

| 領域 | 既存定理 | 分類 | 状態 |
|---|---|---|---|
| 中域 b−a+2 ≤ d < b | `YearEnd.U2PaidLargeDIncludingZeroAnchors1225`（`u2_all_intrinsic_native_widths_include_the_zero_anchor_boundary`、p∈Fin(b+1) の天然幅判定）、`U2PaidLargeDNative1225` | 1 | r1327 で除去済み。上界モデルの中域 8,853 件のうち 4,823 件を閉じる。§6.110 を経由する必要はない |
| 高欠損 d ≥ b、a ≥ 12、b ≥ 49 | `PaperPencil.u2_the_entire_actual_second_leaf_above_the_larger_axis_at_every_format_from_twelve_by_forty_nine_has_the_original_grid`（12≤a, 49≤b, E≤3b, b≤d） | 1 | r1327 で除去済み。この範囲を丸ごと閉じる |
| 高欠損・中域・低域で a ≥ 8 の一部 | `ClaudeChart.grid`（上の定理の上流 `u2_any_unrounded_integral_bank_pays…` と `u2_arbitrary_original_native_pivot_rectangle_pays_the_all_q_physical_bank` を、12≤a なしで直接合成） | 3 | r1328 で除去済み。上界モデルで 18,356 件を閉じる（a=8..11 で約1,000件ずつ） |
| 高欠損 d ≥ b、a = 5,6,7,8 | 該当する既存定理なし | 4/5 | 主要な残余：上界モデル 27,916 / 56,618 / 63,006 / 23,282 件。b≥25000 の無限族もここにある |
| 高欠損 d ≥ b、a = 9..11、および a ≥ 12 で b < 49 | 一部のみ（Chart） | 3→4 | 有限 |
| 低域 d < b−a+2 の残り | bandModel、Chart の一部 | 3/4 | a=5 で 2,836 件（上界） |

**高欠損の a=5..7 で Chart が働かない理由（数式で確認済み）。** 上流の補題は `E² ≤ r·L` を必要とします。r = ab − E なので、a=5 ではこの不等式から E ≤ 1.79b が出ますが、高欠損域は E ≥ 2b+3 です。したがって、この系統の定理は a=5..7 の高欠損域には原理的に届きません。元の定理に `12 ≤ a` が付いているのは、まさにこの不等式のためです。

## 4. 本当に不足する補題（正確な型）

未解決の命題は、追加仮定なしの同値 r1328 によって次の形まで縮みました（ClaudeR1328 の `r1328_target_unfolds` で rfl 確認済み）。

```lean
RectangularH3.Reduction980.secondPort1113
  (RectangularH3.ClaudeU2.after1328
    (RectangularH3.U2Sector40.trim1112 (RectangularH3.Reduction980.tail1098
      RectangularH3.U2Sector40.bounds1086 RectangularH3.U2Sector40.region1086
      RectangularH3.U2Sector40.further1094)))
```

この命題の主要部分を閉じるには、次の補題が必要です。上界モデルで残る 183,564 件のうち、約 17 万件が a=5..8 の高欠損域にあります。

```lean
theorem missingHigh {a b c : ℕ} (st : RectangularH3.Strict a b c)
    (ha : a ≤ 8)
    (hE : RectangularH3.deficit a b c ≤ 3 * b)
    (hd : RectangularH3.L a b + b ≤ RectangularH3.deficit a b c)
    (hc : c = RectangularH3.Backwards107.smallRankHigh0225 a b (RectangularH3.expected a b c))
    (hL : RectangularH3.L a b + 5 ≤ c)
    (hard : RectangularH3.Backwards107.CurrentP71.hard a b c (RectangularH3.expected a b c)) :
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```

（12個の否定ヒットと scope の条件を仮定に加えてもかまいません。それでも、この形の既存定理は見つかっていません。）

ほかに次の有限部分が残ります。

- 高欠損の a=9..11（b<25000）と、a≥12 で b<49 の部分。
- 中域と低域で、paid 判定と Chart が外れる部分（上界モデルで a ごとに数十〜数百件）。

これらは形式ごとの有限体証明書（ClaudeGaleFrame.group、第4段）で処理できます。ただし数が多いので、まず否定ヒット12個を Python に移植し、実際の件数を確定させる必要があります。

V24 で対応するのは第8章の高欠損中央域（E > 2L、m=1）です。この域では `E² ≤ rL` を使えないため、別の方法が要ります。分類は 4（既存の数学的証明の Lean 化）ですが、原稿の該当ソースは手元にありません。

## 5. 再現

- main 系統（LEAN_PATH = auto, build6, g01, build, lp_main）
  1. AutoGen
  2. AutoMain（M.items を出力）
  3. AutoL（env65 を先頭に置く、L.items を出力）
  4. ClaudeChart
- 移送：join/runE.sh（ClaudeJoinE.lean、targetsE.txt）→ JoinedClaudeE.olean（420MB、sha256 は SHA256SUMS）。
- small＋結合：`python3 gen1327.py`（transferredE.txt から ClaudeR1327.lean を生成）→ mk8.sh ClaudeR1327 → chk8.sh ClaudeR1327。
- 移送 F：join/runF.sh（ClaudeJoinF.lean、対象 ClaudeChart.grid）→ JoinedClaudeF → mk8.sh ClaudeR1328 → chk8.sh ClaudeR1328。
- 厳格設定：`-j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000`。
