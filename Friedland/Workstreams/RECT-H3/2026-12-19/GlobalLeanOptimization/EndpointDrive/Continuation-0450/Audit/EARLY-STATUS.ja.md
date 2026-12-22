# Early grouped / odd-seven diagonal completion, Continuation-0450

基準は実P31 `RectangularH3.Backwards107.scopeAfterOddFiveBottom0411`（P30 の grouped gate の後に odd-five-bottom を除いた正準 Scope）。前回の a=7 odd t4 全枝、P27 noncyclic、P28/P29/P30/P31 公式根、旧幾何証人は固定。今回の追加結論は P31 がすでに除外している集合の定理的範囲同定であり、公式cut増分ではない。全て同一の既受理 `grid_of_grouped_budget0411` / `grid_of_active_grouped_gate0411` の実幾何消費であり、別々の標点を合成していない。

## 定理的出口
- t3（a=7、b=2m+1、c=2m+9=b+8）: m≥27 は m=9n+s, n≥3, 0≤s<9 の単一共通所有者/幅/配分表。全行和、合法辺、actual width、同幅 quota、slot と delivery を `omega` で全 n,s に対して供給。m=3..26 は三つの実rank層の共通アフィン表に対する有限整数ゲートだけを検証し、行列証明は再生成しない。両範囲を実P31の h.1.2.2 へ消費済み。
  - `RectangularH3.EarlyTransport46.grid_odd_seven_t3_0450 {m : ℕ} (hm : 27≤m) : GridSpan 7 (2*m+1) (2*m+9) (expected 7 (2*m+1) (2*m+9))`
  - `RectangularH3.EarlyTransport46.grid_odd_seven_t3_short0450 {m : ℕ} (hm : 3≤m) (hu : m≤26) : GridSpan 7 (2*m+1) (2*m+9) (expected 7 (2*m+1) (2*m+9))`
  - `RectangularH3.Backwards107.no_odd_seven_t3_full_p31_0450 {m : ℕ} (hm : 3≤m) : ¬scopeAfterOddFiveBottom0411 7 (2*m+1) (2*m+9)`
  - `RectangularH3.Backwards107.no_odd_seven_t3_strict_p31_0450 {b c : ℕ} (hS : Strict 7 b c) (ho : b%2=1) (hc : c=b+8) : ¬scopeAfterOddFiveBottom0411 7 b c`
  - これは rank-top / Cap 追加仮定すら要さず、Strict 全形状の空性。
- t5（a=7、b=2m+1、c=2m+11=b+10）: m≥128 は m=4n+s, n≥32, 0≤s<4 の単一共通アフィン表。whole-tail 実出口・Scope空性受理。
  - `RectangularH3.EarlyTransport46.grid_odd_seven_t5_0450 {m : ℕ} (hm : 128≤m) : GridSpan 7 (2*m+1) (2*m+11) (expected 7 (2*m+1) (2*m+11))`
  - `RectangularH3.Backwards107.no_odd_seven_t5_p31_0450 {m : ℕ} (hm : 128≤m) : ¬scopeAfterOddFiveBottom0411 7 (2*m+1) (2*m+11)`
  - `RectangularH3.Backwards107.no_odd_seven_t5_shape_p31_0450 {b c : ℕ} (hb : 257≤b) (ho : b%2=1) (hc : c=b+10) : ¬scopeAfterOddFiveBottom0411 7 b c`
  - m=4..22 は三つの共通アフィン表の実GroupedBudget/無条件GridSpanがstrict・公理監査・K受理済み（object 5e27ef97…）、m=23..74 は非負傾きアフィン、m=75..127 は符号付きアフィン。後者の負傾きは n=m−75 ≤52 による Nat 減算正当化と同じ配分からの quota 読戻し。m=23..74 の共通アフィン shape+budget は strict7.086秒/2918928 KiB・公理監査2.191秒・K受理（object f298d079…）。m=75..127 の符号付きshape+budgetと両区間の無条件GridSpan消費を同一ファイルに併合し、strict8.957秒/2954388 KiB・公理監査1.859秒・K受理（object 9fb5bacf…）。したがって m≥4 の全範囲で無条件GridSpan供給済み（4..22,23..74,75..127,128+）。実P31の一括形状空性最終消費も strict2.858秒/3443040 KiB・公理監査2.445秒/3400448 KiB・独立K受理。設定-M3350は変更なし。ピークRSSはLean内部制限と同一物ではない。object 6011feb38f55c860557c39ad5072ceec37364d125804a7c4926e3b1646654138。
  - `RectangularH3.Backwards107.grid_odd_seven_t5_except_three_0450 {m : ℕ} (hm : 4≤m) : GridSpan 7 (2*m+1) (2*m+11) (expected 7 (2*m+1) (2*m+11))`
  - `RectangularH3.Backwards107.no_odd_seven_t5_full_except_three_p31_0450 {m : ℕ} (hm : 4≤m) : ¬scopeAfterOddFiveBottom0411 7 (2*m+1) (2*m+11)`
  - `RectangularH3.Backwards107.odd_seven_t5_p31_only_three_0450 {b c : ℕ} (hb : 7≤b) (ho : b%2=1) (hc : c=b+10) (hP : scopeAfterOddFiveBottom0411 7 b c) : b=7 ∧ c=17`
  - これにより rank-top 追加条件なく、当該形状の実P31残存は (7,7,17) のみ候補。ただしこの一点のliveを証明したわけではない。
  - m=3 (7,7,17;29) は現時点で実P31 live 未確認の具体候補。外部の小配分探索550回転候補で grouped gate 証人を発見しなかった。Leanによる不可能性を証明したわけではなく、H3反例でもない。M≤7、隣接sum≥7、同一幅group、slot/deliveryの実制約を保持した検査。旧基本 Pencil/Spare/Matchingの算術条件も不成立候補。新規個別F2行列生成は停止。
- 公式cut増分：0（P31の既cut範囲を正確に証明）。他 a、他 parity、t≠3/4/5 はこの定理で閉じない。

## 検証
- 全て単一 dispatcher / -j1 -M3350 / strict・公理監査22秒 / 独立K17秒 / floor4450000 KiB。標準3公理 propext, Classical.choice, Quot.sound のみ。旧受理物はハッシュ照合のみ。純検証と queue/guard 待機は別。
- .accepted はソース、olean、strict（監査含む）、独立Kログの SHA-256 を保持。個々の時刻・待機は h3-dispatch-2159/events.jsonl に記録。
- T5 Shape/BudgetとT3 Budgetで初回未使用変数・不要simp lint エラーを修正。数学的反例や kernel 失敗ではない。T5 r3 は未起動・SHA更新競合で invalid ticket、r4のみ新受理。失敗ソース・ログは Diagnostics に保存。
- 23..74 symbolic と75..127 symbolicを一つの共通配分から読戻す方式を採用し、52および53点の個別行列証明を生成しない。ShortEmpty/MidEmptyの二つの重複P31 wrapper は未起動のうち廃止し、最終実P31形状定理だけに統合。未起動のMid23/Mid75 Shape+Budgetも定理名・物理表を変えず各一ファイルへ束ねる。strict実測で停止なら元の分割へ戻す。旧分割ソースはSourceCandidates。Mid23/Mid75の未起動消費器もsigned75Budgetへ併合し、同じ定理名を保つ一つの検証キューへ縮小。

## 封印・終了
Seals/SEALS.tsv の最大3受理物単位の5封印（最後は2物、各 source/olean/strict+audit/K/receipt/guard/audit-decls）はローカルSHA照合済み。METRICS.tsv に全14受理の実測（純strict、audit、K、待機等）を保存。遠隔push/readbackは親担当のみ。追加作業・再検証は停止し、共有検証順優先度を通常へ戻す。最終H3未完成、公式提出なし。
