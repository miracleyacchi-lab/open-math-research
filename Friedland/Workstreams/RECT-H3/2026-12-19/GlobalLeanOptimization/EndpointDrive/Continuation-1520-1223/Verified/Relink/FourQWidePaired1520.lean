import FourP50OrdinaryThin1520
namespace RectangularH3.Backwards107
open RectangularH3.Four.V24

/-- Actual P50 true-right-endpoint wide a4 early obligation. All ordinary
budgets are now consumed, only genuine Paired1225 remains. -/
theorem four_q_early_wide_iff_paired1520 :
    (∀ {b c:ℕ}, Strict 4 b c→ScopeRankTopGuard0711 scopeAfterFiveM181140 4 b c→
      10≤b→c≤L 4 b+4→GridSpan 4 b c (expected 4 b c)) ↔
    (∀ {b c:ℕ}, Strict 4 b c→ScopeRankTopGuard0711 scopeAfterFiveM181140 4 b c→
      10≤b→c≤L 4 b+4→Paired1225 b c→GridSpan 4 b c (expected 4 b c)) := by
  constructor
  · intro h b c hs hq hb hc _
    exact h hs hq hb hc
  · intro h b c hs hq hb hc
    by_cases hp:Paired1225 b c
    · exact h hs hq hb hc hp
    · exact four_p50_ordinary_grid1520 hs hq.1 hb hp

/-- The actual P50 wide a4 smallDeficit leaf, with its original bound and
true top guard intact. No new Cut, no extra Cap on Q. -/
theorem four_q_deficit_wide_iff_paired1520 :
    (∀ {b c:ℕ}, Strict 4 b c→ScopeRankTopGuard0711 scopeAfterFiveM181140 4 b c→
      10≤b→deficit 4 b c≤3*b→GridSpan 4 b c (expected 4 b c)) ↔
    (∀ {b c:ℕ}, Strict 4 b c→ScopeRankTopGuard0711 scopeAfterFiveM181140 4 b c→
      10≤b→deficit 4 b c≤3*b→Paired1225 b c→GridSpan 4 b c (expected 4 b c)) := by
  constructor
  · intro h b c hs hq hb hc _
    exact h hs hq hb hc
  · intro h b c hs hq hb hc
    by_cases hp:Paired1225 b c
    · exact h hs hq hb hc hp
    · exact four_p50_ordinary_grid1520 hs hq.1 hb hp

#print axioms four_q_early_wide_iff_paired1520
#print axioms four_q_deficit_wide_iff_paired1520
end RectangularH3.Backwards107
