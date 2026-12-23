import P50RankTopScope1140
import P44SevenEarlyWidth1059
namespace RectangularH3.Backwards107

/-- Actual P50 true-top early leaf: add the proved bound for the positive
diagonals at first-axis width seven. The other already-reduced conditions
R are unchanged; in particular no new Cap condition is required. -/
theorem p50_early_seven_positive_trim1550 (R : Scope) :
    (∀ {a b c},Strict a b c→ScopeRankTopGuard0711 scopeAfterFiveM181140 a b c→
      c≤L a b+4→R a b c→GridSpan a b c (expected a b c)) ↔
    (∀ {a b c},Strict a b c→ScopeRankTopGuard0711 scopeAfterFiveM181140 a b c→
      c≤L a b+4→R a b c→(a=7→L a b<c→b≤147)→GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hQ hc hR _
    exact h hs hQ hc hR
  · intro h a b c hs hQ hc hR
    apply h hs hQ hc hR
    intro ha ht
    subst a
    exact p44_seven_early_positive_width1059 hs ht hc hQ.1.1.1.1.1.1.1

#print axioms p50_early_seven_positive_trim1550
end RectangularH3.Backwards107
