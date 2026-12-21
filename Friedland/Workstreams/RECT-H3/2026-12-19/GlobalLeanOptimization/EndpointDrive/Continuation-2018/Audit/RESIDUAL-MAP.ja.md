# 現行の累積根と必要な最終型
基準コミット 5e6a34c389ddfbf2c7885c75732a4d565b36969a。原定義は凍結 `ThirdOfficialAfterRestored387Ends.lean`、旧算術分割は軽量オブジェクトと本体が同一の `Coverage.lean` を使用する。

```lean
abbrev Scope := Nat → Nat → Nat → Prop
abbrev Goal (a b c : Nat) := GridSpan a b c (expected a b c)
def Cap (P : Scope) (a b c : Nat) : Prop :=
  c + 1 < Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c
def Ends (P : Scope) : Prop :=
  ∀ a b c, Strict a b c → P a b c → Cap P a b c → Goal a b c
def afterHit (P hit : Scope) : Scope :=
  fun a b c => P a b c ∧ Cap P a b c ∧ ¬hit a b c
def Valid (hit : Scope) : Prop := ∀ {a b c}, Strict a b c → hit a b c → Goal a b c
```

`P19 = afterHit scopeAfterHigherWideSqrt1828 sharedSpineCase3aHighHit0848`。
P19は旧HIGHER広幅平方根、13≤a・L+10≤E・2E≤3b の旧高欠損、D2・D7・D9、A17第五群以前、Pencil/Spare/Matching、CENTERED7形式等を既に保持する。旧二切断を今回の減少に数えない。
`P20 = scopeAfterHigherStaticBudget2018 = afterHit P19 higherStaticBudgetHit2018`。
P20を得た証明は `RectangularH3.Backwards107.official_after_higher_static_budget_2018 : H3Exact ↔ Ends scopeAfterHigherStaticBudget2018`。旧P19と別の同値を並べたのではなく、`valid_higher_static_budget_2018` を実際に消費した。新Hitは幅の下限なし、ただし正確な条件は `General/Verified/OfficialAfterHigherStaticBudget2018.lean` を参照すること。算術証明のカタログ全域や HIGHER 全分岐を切断したものではない。

`afterHit` の括弧を外して `¬hit` 群だけと見なさない。各段はその直前のCapも保存する。とくに既存の `Cap full` を祖先に持つため、切断穴ができて見かけ上右端となっただけの点を、改めて一般除外したと数えない。同じRの区間左側へ `grid_on_smaller_critical_plateau` で運ぶのは有効だが、左側が最新Scope+Capに生きているとは限らない。全ての新証人は元前提に対し `Valid` と `afterHit_iff` を実消費する。

## 判定表（すべて最新の Strict / Scope / Cap と交差）
| 枝 | 採る最短経路 | 何を供給できるまでは残すか |
|---|---|---|
| HIGHER・LOWDEFICIT | 既受理の同一配置t=0幾何と幅非依存の整数予算でP20を実際に縮小。 | 新Hitの枠負荷、支持、接触不等式等を満たさない分岐は別。Case3a高欠損と重複計上しない。 |
| smallDeficit: BAND・D8 | 既受理の固定物理入口と三角条件を継続。紙面の実Gale witnessが安く独立受理できると示せた時のみ代替。 | `GridSpan 13 13 95 135` と `GridSpan 13 38 375 437`。P19でのlive証拠は使用するだけ、再検証しない。 |
| early: 第三ギャップ | 元同一点の一般G9、または既存物理証拠から実際に閉じられる狭枝を別に判定。 | 有限有理族が全悪配置を覆うこと、同一ロスター上でG8費用一回、元G2のhzero。一般を割当表の追記のみで完了扱いしない。 |
| firstAxes / largeFirst | 広い条件を与える既存の一般構成と実証人を優先し、紙面定理の正確な仮定を照合する。 | a≤12 又は a≥48の各内部に残るScope。7.32(1),(3),(4)、8.2、8.4 は単一の結論を全枝へ移す根拠ではない。 |
| smallWide / smallLower / smallUpper34 / smallUpper35 | 紙面第16版8.4を、旧7.32、旧7.27、新中央とa=12上側に分けて比較。 | 新中央は受け手の同一第二因子上のランクと容量。旧7.32は適用域に応じた実配分または有限原証人。 |
| outer / braid / projective | 既受理の原配置構成または候補の幾何と、共通開・全射の間で再利用可能部分を抽出。 | 同じ座標配置での全接行列；幾何入力に未供給があるため旧状態のまま。 |
| centered / upper47 | 既受理CENTERED7形式は祖先にある。G29は 8残差のdet を実入口に渡すか独立した物理証人。 | `GridSpan 25 47 75 608` とその公式消費。紙面q=152の行列は別配置。 |

## P20で固定3端点が残存することのLean証拠
`General/Verified/HigherStaticFixedScope2018.lean` の
`band_live_after_static_2018`、`d8_live_after_static_2018`、`g29_live_after_static_2018`
が各々 `P20 a b c ∧ Cap P20 a b c` を供給する。P19のlive・Capを輸送し、新Hitの否定はそれぞれ
(E=34≤3B) と (k≥3,k+B=13) の矛盾、
(2B≤57) と (3+2n<13,k=3+n,k+B=38) の矛盾、
(E=567<c=75) の矛盾。
`three_fixed_goals_of_static_ends_2018 (h : Ends scopeAfterHigherStaticBudget2018) :
    GridSpan 13 13 95 135 ∧ GridSpan 13 38 375 437 ∧ GridSpan 25 47 75 608`
は残存課題を**抽出する含意**であり、いずれの無条件証明でもない。

## さらに受理した最終根
`P21 = scopeAfterA17Next52018 = afterHit P20 wingA17Next5Hit2018`。
`RectangularH3.Backwards107.official_after_a17_next5_2018 : H3Exact ↔ Ends scopeAfterA17Next52018` は P20 を直接消費する。
Hitは (a=17,58≤b≤60,c=b+18)。この三つの右端のみが新しい第三ギャップ除外。P20で既除外のHIGHERや19:20の二切断と重複しない。上の表のScopeはP21に更新する。
三固定端点はa=13または25のため、このA17 hitとも交わらない。

最終P21への実輸送も `LatestFixed/Source/A17Next5FixedScope2018.lean` で受理した。
`RectangularH3.Backwards107.band_live_after_a17next5_2018`、`d8_live_after_a17next5_2018`、
`g29_live_after_a17next5_2018` は各々 `P21 a b c ∧ Cap P21 a b c`。P20の証拠とa≠17のみを消費し、以前の定理を再計算していない。
Strict 4.789秒／3,120,344 KiB、独立1.824秒／2,679,656 KiB、標準3公理。
前二回の失敗は不足していた検索路（`CumulativeFixedLive1920`、`BandPilotScope1624`）、K未実施。
P20固定三点で実際に受理された入力閉包を揃えた第三回で両相合格。これらは生きた義務の抽出であり、固定三点を閉じたものではない。
