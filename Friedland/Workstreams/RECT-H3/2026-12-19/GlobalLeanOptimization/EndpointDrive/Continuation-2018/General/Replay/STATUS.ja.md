# HIGHER の t=0 実幾何による一般切断

旧最新根は official_after_higher_and_case3a_high_1920。
その根を実消費し、幾何を再検証せず次を厳格Leanと独立カーネルで受理した。

RectangularH3.Backwards107.valid_higher_static_budget_2018 :
  Valid higherStaticBudgetHit2018

RectangularH3.Backwards107.official_after_higher_static_budget_2018 :
  H3Exact ↔ Ends scopeAfterHigherStaticBudget2018

後者の Scope は
  afterHit (afterHit scopeAfterHigherWideSqrt1828 sharedSpineCase3aHighHit0848)
    higherStaticBudgetHit2018
に定義的に一致する。新しい切断の正確な内容は、
旧 Scope + Cap のうち、原 t=0 の有限な枠負荷と静的Schubert矛盾に必要な
k、n、B および全不等式が成立する形式。定義の式を緩めず
LowDeficit.higher_actual_t0_grid1759 にそのまま渡した。
b≥350、旧平方根の特定k、E>2b、4E<5L、L+2f<f²を追加仮定にしない。
旧HIGHER全部や、紙面第16版の残り全域が閉じたという主張ではない。

- Strict R1 4.904 s / 3,121,140 KiB
- 独立K R1 1.536 s / 2,676,336 KiB
- 両宣言の公理: propext, Classical.choice, Quot.sound
- 元の実幾何、既存公式根、固定条件は再走しない。

数値探索 audit-static-candidates.py と CANDIDATES.tsv は点の選定用。
旧Scope/Capを完全計算したリストではないため件数を公式除外数に数えない。
最小の新枝は一般定理で切り、数表の全件をLean化する必要はない。
同一c階数区間の単純な上端からの切断案は、旧Scopeが既に Cap full を
含むため新規除外にならないと判断して停止した。

## 再現

既受理 Continuation-1920/Endpoints の再生を参照し、Strictの選択順と
同一オブジェクトの独立K用通常ファイル投影を保つ。新しい消費側だけを
各検索パスの先頭に置く。ハッシュは INPUT-PINS.sha256 を照合。
固定のLean 4.33.1、-j1、-M3350、warningAsError、Strict22秒、K17秒、
共有flock、MemAvailable≥4,450,000 KiB。生ログと正確な入力選択は
Verified/ とこのディレクトリに保存。

入力照合例:
- (17,29,279;426) は旧正確Scope+Cap、k=5, n=2, B=24 の新条件、
  そして無条件GridSpanが実際に合格。ここは b<350 であり、新しい切断が
  空集合でないことを示す。Strict 4.771 s / 3,141,156 KiB、
  K 1.554 s / 2,677,536 KiB、許容公理3件。
- BAND、D8、G29は新しい hit に入らない。BANDは E≤3B と k≥3、
  D8は 2B≤E と枠による k 上限、G29は E<c と矛盾する。
  それぞれ not_new_band_hit_2018、not_new_d8_hit_2018、
  not_new_g29_hit_2018 として同じログで受理。

## 三固定残存端点（新しい累積 Scope 上）

HigherStaticFixedScope2018 は、受理済み CumulativeFixedLive1920 と三つの
non-hitを消費して、以下を全て厳格・独立カーネルで受理した。

- band_live_after_static_2018 :
  scopeAfterHigherStaticBudget2018 13 13 95 ∧ Cap scopeAfterHigherStaticBudget2018 13 13 95
- d8_live_after_static_2018 :
  scopeAfterHigherStaticBudget2018 13 38 375 ∧ Cap scopeAfterHigherStaticBudget2018 13 38 375
- g29_live_after_static_2018 :
  scopeAfterHigherStaticBudget2018 25 47 75 ∧ Cap scopeAfterHigherStaticBudget2018 25 47 75
- three_fixed_goals_of_static_ends_2018 (h : Ends scopeAfterHigherStaticBudget2018) :
  GridSpan 13 13 95 135 ∧ GridSpan 13 38 375 437 ∧ GridSpan 25 47 75 608

最後は明示した Ends の仮定を消費する未解消義務の抽出であり、それぞれの
無条件GridSpanではない。厳格 4.447s / 3,121,516 KiB、独立K 1.561s /
2,677,360 KiB、許容公理3件。共有する入力は全て同じSHA。Cumulative側にだけ
必要な9モジュールを、FIXED-LIVE-DELTA-PINS.sha256 と
materialize-fixed-delta.sh により正確な通常ファイルで復元する。
