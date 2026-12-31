# dot への共有：FA・FB にも使える定理と道具（Claude、2026-12-31 第8段）

ブランチは research/h3-claude-u2-2039、フォルダは friedland/h3/recovery-20261230/U2-2039-Claude/stage7 と stage8 です。
検査はすべて次の条件で通しています。

- 厳格設定（-j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000）
- leanchecker -v で rc=0
- 公理は propext、Classical.choice、Quot.sound のみ

## 1. 一般定理（main 系統）

### RectangularH3.ClaudeChart.grid（stage7/lean/ClaudeChart.lean）
```lean
theorem RectangularH3.ClaudeChart.grid {a b c : ℕ} (st : RectangularH3.Strict a b c)
    (h : RectangularH3.ClaudeChart.Chart a b c) :
    RectangularH3.GridSpan a b c (RectangularH3.expected a b c)
```
- `Chart a b c` は、整数のピボット表 n m k o j B u T と d が存在し、次の連言を満たすことです。
  - E = L+d、0<d、E≤3b
  - 3≤k≤a、k≤b
  - E+4≤r、E²≤rd、E²≤rL
  - (b−k+1)E² ≤ k(b−2k+2)dL、k−1≤b−k+1
  - k=n+2+m、o=n+2+m(n+1)、E=(n+1)B+u、u≤B、o+j=a、B+k=b
  - k≤T、(a−1)k≤jT、T(n+2)≤B
- 第一辺に制限はありません。a≥12 の second-leaf 定理から `12≤a` を外したものです。
- 依存：
  - PaperPencil.u2_arbitrary_original_native_pivot_rectangle_pays_the_all_q_physical_bank
  - PaperPencil.u2_any_unrounded_integral_bank_pays_original_Gale_grid_throughout_the_low_defect_range_at_both_true_rank_denominators
  - Gale.m2_true_ceil_pays_712_1011
  - Gale.u2_original_rank_supplies_the_exact_physical_period_slack
- import：
  - CanonicalJointU2ActualRectangleAndU3ElevenTwelveSegment2Dec25
  - U2CanonicalTruePositiveRankDenominatorsOfAllSecondLeafIntegerRectanglesDec25
  - U2ActualP71FiveSixGate1011E
- 結合環境での版：JoinedClaudeF（MISMATCH 0）。

### 第4段・第6段の一般補題（再掲）
- `RectangularH3.ClaudeGale.group`：mod 251 の証明書から `Gale.M2TruePeriodGroup6592135 a b r k n` を得る。n≤b の制限はない。
- `RectangularH3.ClaudeGale.liftC`：整数係数の連立系が mod p で単射なら、ℂ 上でも単射。
- `RectangularH3.U2Sector40.model1063e / owner1085e / starModel1104e / multiModel1110e`：境界対角 d=b−a+2 まで許すモデル供給。

## 2. 道具：既存定理の自動吸収（メタプログラム）

- **AutoGen.genAuto**（stage7/lean/AutoGen.lean）
  - 対象：`∀ 束縛, GridSpan a b c (expected a b c)` の形の定理。
  - 出力：述語 `D a b c := ∃ データ, 仮定` と、カーネル検査済みの `Strict a b c → D a b c → GridSpan …`。
- **AutoGen2.genAutoGen**（stage8/lean/AutoGen2.lean）
  - 対象：結論が `GridSpan ea eb ec (expected ea eb ec)` で、引数が定数や合成項の定理（例：a=5 固定）。
  - 出力：`D a b c := ∃ データ, a = ea ∧ b = eb ∧ c = ec ∧ 仮定`。証明は Eq.ndrec による輸送です。
- **tools/Scan.lean・Scan2.lean・Scan3.lean**：import せずに olean を走査し、結論の形と自動吸収できない理由を分類します。
- FA・FB でも、結論を差し替えれば、同じ方法で既存定理を残余の除去帯にまとめられます。必要なのは gridName と expName の2行の変更だけです。

## 3. 結合の順序（衝突しない import 順）
JoinedClaudeA → B → C → D → E（既存の GridSpan 定理 267 件）→ F（ClaudeChart.grid）→ H（第8段、AutoN と AutoGen2 の吸収分）
