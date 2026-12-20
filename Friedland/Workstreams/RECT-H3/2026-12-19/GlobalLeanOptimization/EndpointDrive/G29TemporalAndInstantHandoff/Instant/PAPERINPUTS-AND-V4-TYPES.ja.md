# 長方形H3 第4版・全13欄の実装台帳

これは第4版の変更・証明の提出ではない。欄番号は Lean `Target.lean::RectangularH3.PaperInputs` の宣言順を使う。論文の row 13 = largeFirst や early-first 残差の並びとは別。型の文字列を言い換えず、下の生ソースと同封ファイルを正とする。

## 公式への出口と互換性

1. 当初の13欄は `RectangularH3.span_of_paper_inputs (p : PaperInputs) {a b c} (h : Strict a b c) : SpanAt a b c` が `Coverage.partition` で消費する。`official_of_paper_inputs (p : PaperInputs) : H3Exact` は `exact_iff_grid.mpr` と `grid_of_complex` を適用する。
2. 第4版の本線では、三つの狭幅は `Backwards107.Middle` に入れ、残りを `Backwards107.PaperRows` に入れる。 `Backwards107.literal_child_iff_paperRows (m : Middle) : Reference.H2 ↔ PaperRows child`。 `reference_h3_iff_child_slim136 : Reference.H3 ↔ Reference.H2` が四除外を戻す。ここで H2 は H3.R1.H2 の child で、別の長方形H2ではない。完全な元のアダプターとは別に、研究再生の `Backwards107.Parametric` 版は第三ギャップ処理を明示引数 `hThird` として受ける。これを無条件の公式成立と呼ばない。
3. 盤面縮約の順序は `Need`（strict、active、Cap、第三ギャップが c=a+b+1 のときの tail）から `Late`（追加で 13≤a、L+5≤c、3b<E）。 `Cap P a b c` は「c+1 が許容範囲内かつ同じ P なら critical rank が変わる」。 `all_iff_ends` の projection は d≥c かつ rank 等号のときだけ、複素実現を先に縮めてから小さい有限格子へ戻す。既存の大きな格子マークをそのまま縮小盤面の許容証人としない。
4. `SpanAt a b c` は複素接和全射、`Goal a b c` は元の有限格子 `GridSpan a b c (expected a b c)`。固定標点を先に選ぶ。 `grid_of_complex` と `complex_of_grid` を明示的に使う。 `expected` は `Nat.ceilDiv`、`deficit` と `L` は Nat 減算。 `ℤ/ℚ/ℂ` に移す際は減算非負の仮定を先に出す。
5. 公式提出制約（許容 import、512 KiB、1200s/1800s）と研究用合格は別。提出はしない。標準公理のみ（`propext`, `Classical.choice`, `Quot.sound` の必要な部分）。

## 分類（義務に対する分類。欄全体の分類ではない）

A=既存検証済み宣言を適切な仮定の下で直接消費可能。B=型・境界・符号等の短い接続。C=原数学又は具体整数証明を確認したがLean実装が未完。D=原証明と実入力の対応が未照合。E=指定の数学的推論に確認済みの欠落。F=第4版の最終依存から除外可能。ログに実在する独立検証と strictのみを区別し、Aの本体があることと仮定が全域で満たされたことを区別する。

| # / 欄 | A：消費側／確認済み範囲 | B/C/D/E：残りの最小出口・仮定の供給 |
|---|---|---|
| 1 firstAxes | K: RectangularH3.Four.Jet.four_complete が a=4; firstAxesCell_iff_offTerminal127 が E≤L の末端を除く | B: 5≤a の off-terminal をルーティング。C/D: Axes/PROOF の a=5,6,7–8,9–10,11,12。SIX_ONE は同じ6軸ラベルの実列から SixOneReceiverToGrid145。中心・商・実列 membership は genuine family から。 |
| 2 largeFirst | pencil_grid39, balanced_grid40, strip_grid34, horizon_grid36 は条件つきの出口 | B: a=48–64,65–99,100–141,142–999,≥1000 と b₀ の厳密な割当。D: original FORTYEIGHT/Fourier, FIRST_1000 等の幅・欠損・同一記録の成立。C: その比較／実列を既存端点の仮定にそろえる。旧 E/b の誤不等式は F。 |
| 3 smallWide | 148 の既存 finite, fastShift の範囲。CORE_FANS hReal、hVert residual/fixed-base は独立済み | C: 614の同一 selected point、591/595/597の同じ商・外側基底・π、615の実内側、hReal/hVert を 596 に同じ614選点で一括供給。現稿の実適用は未検証。D: 上側以外の b≥65 台帳・低接触・別高さ。 |
| 4 early | 既存短軸、対角、一部第3 gap の整数格子証人。ThirdThinFamily109 の薄い系列は K 証拠 | B: third-tail の既存 conditional adapter と strict 端点の選択。C/D: 残る薄枝、奇×奇対角、gap1/2/4 の未覆集合。β の上限だけで full rank としない。 |
| 5 smallDeficit | K: LowDeficitLift127.actual_grid_through_penultimate と row3_of_actual_witnesses / endpoints。SmallDeficit87.exact_split は strict 記録、ここでは K としない | C: longSecond / longThird の実証人。B: 真の liveHi または下向きに届く actual witness。D: reduced-denominator の tail と dual 実列。L+6 の同型定理が使える箇所だけ使う。 |
| 6 smallLower | A: 既存の import 再生済み部分 | 再生中：MidRotor17P3 を通過済みの時点から先の閉包 → MidLowerResult → SmallLowerAssembly27 → MiddleFinal28 → ActualNarrowChild。既存ソースの再生であり新幾何を作らない。 |
| 7 smallUpper34 | A/K: NarrowFinal28 | B: narrow 三欄の既存 consumer に渡すだけ（境界 b≤34）。再実装 F。 |
| 8 smallUpper35 | A/K: U35Final | B: 35≤b≤64 のまま同じ consumer。再実装 F。 |
| 9 outer | A: OuterNearReceiverFrame59 の条件つき実 receiver 線形判定、lift_normalized_minor | C/D: LINEAR_MIXED (b≤3(c−L)) と SEVEN/EIGHT の原実列。owner の零行と受け手商が同じ実点の A,B,P であること。q'≥150 を一般外幅へ課さない。 |
| 10 braid | A/K: 固定代表の同一配置128行。K: BraidRepPrimaryCore の同一配置1,096行 | C: 同じ raw family の群150行＋通常57行、自由通常1257以上の実リフト。D: 他の受信者、parking、全BRAID dispatcher。独立に選んだ存在証人を単純合算する推論は E。 |
| 11 projective | A: 108→142 の条件つき rank/record・143 の費用アダプタ。固定(25,100,500)費用 terminal は strict-only | C: primaryセル微分、同じ projected pair 曲線上の内側 q(t), outer Z(t), dZ と内側微分を同じ記録から。D: 全箱の quotas、small contact 直和。 |
| 12 centered | A/K: 2,606配送区間、closedWidthMass25 等、paired(25,76,157)と Hall(25,25,55)の無条件の固定 GridSpan、同一マスクの容量 consumer | C: 26〜47 残幅を既存4幅再生、同じ選択の容量、Hall/Canonical 全域。G29 同一raw38ブロックは有限整数 C、Lean transfer は未完。配送質量だけで容量を結論する推論 E（局所反例、全域構成の反例ではない）。新しい容量ゲート F。 |
| 13 upper47 | A: 4端点と条件つき566/143等の consumer（該当する場合だけ） | C/D: HIGHER/MARKED の raw frame、INTEGER_CONTACT の実平衡 graph と Hessian、CONCENTRATION の packed rank。実費用は同一点、同じ記録、同じ cap。29×8 MARKED nonself 1組の有限 C は全域ではない。 |

## タスクの受入基準

編集するのは各 unit の新規宣言だけ。他の担当の出力型と互換を確認する。型を推測せず同封の namespace・import・`#check @...` と照合する。全入力の供給が書けない場合、当該 source 定義、型、未供給仮定、数学の該当節、再生した結果と最小エラーを返す。未確認は D であり、主張が偽とは限らない。各 unit の strict + independent + 公理監査が揃うまで「Lean 完了」ではない。

## 公式と同型の研究命題・13欄（Target.lean）

```lean
def H3Exact : Prop :=
  ∀ a b c : Nat, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D,
    ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))


structure PaperInputs : Prop where
  firstAxes : ∀ {a b c}, Strict a b c → a ≤ 12 → SpanAt a b c
  largeFirst : ∀ {a b c}, Strict a b c → 48 ≤ a → SpanAt a b c
  smallWide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 65 ≤ b → SpanAt a b c
  early : ∀ {a b c}, Strict a b c → c ≤ L a b + 4 → SpanAt a b c
  smallDeficit : ∀ {a b c}, Strict a b c → deficit a b c ≤ 3 * b → SpanAt a b c
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  outer : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 400 * a ≤ b → SpanAt a b c
  braid : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b → b < 400 * a →
    L a b + 5 ≤ c → c ≤ L a b + b → SpanAt a b c
  projective : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b →
    L a b + b < c → SpanAt a b c
  centered : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  upper47 : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    2 * L a b ≤ c + 5 → SpanAt a b c
```

## 第4版 10残差＋3 middle の適用型（研究 Parametric 版。元 PaperOrder126 と区別）

```lean
structure Middle : Prop where
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c

/-- A cap is only charged if the available third-gap proofs do not
automatically handle it. The third gap is c = L+3 = a+b+1. -/
structure Need (tail : Nat → Nat → Prop) (P : Scope) (a b c : Nat) : Prop where
  strict : Strict a b c
  active : P a b c
  cap : Cap P a b c
  third : c = a+b+1 → tail a b

/-- Common guards imposed before any of the width geometries. -/
structure Late (tail : Nat → Nat → Prop) (P : Scope) (a b c : Nat) : Prop extends Need tail P a b c where
  row : 13 ≤ a
  gap : L a b + 5 ≤ c
  cost : 3*b < deficit a b c


structure PaperRows (tail : Nat → Nat → Prop) (P : Scope) : Prop where
  early : ∀ {a b c}, Need tail P a b c → c ≤ L a b + 4 → Goal a b c
  firstAxes : ∀ {a b c}, Need tail P a b c → a ≤ 12 → L a b + 5 ≤ c → Goal a b c
  smallDeficit : ∀ {a b c}, Need tail P a b c → 13 ≤ a → L a b + 5 ≤ c →
    deficit a b c ≤ 3*b → Goal a b c
  largeFirst : ∀ {a b c}, Late tail P a b c → 48 ≤ a → Goal a b c
  smallWide : ∀ {a b c}, Late tail P a b c → a ≤ 24 → 65 ≤ b → Goal a b c
  outer : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 400*a ≤ b → Goal a b c
  braid : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    c ≤ L a b + b → Goal a b c
  projective : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    L a b + b < c → Goal a b c
  centered : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    c + 6 ≤ 2*L a b → Goal a b c
  upper47 : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    2*L a b ≤ c + 5 → Goal a b c
```

