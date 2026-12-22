import OfficialEvenPureQuota1858
import Pure9108120CurrentScope1858
import Odd9PureRoster1858

namespace RectangularH3.Backwards107
open EarlyTransport46

def pureNumericRosterHit1858 (a b c : ℕ) : Prop :=
  Nonempty (PureNumericRoster1858 a b c (expected a b c))

theorem valid_pure_numeric_roster1858 : Valid pureNumericRosterHit1858 := by
  intro a b c _ h
  obtain ⟨w⟩ := h
  exact grid_of_pure_numeric_roster1858 w

abbrev scopeAfterPureNumericRoster1858 := afterHit scopeAfterEvenPureQuota1858 pureNumericRosterHit1858

theorem official_after_pure_numeric_roster_1858 : H3Exact ↔ Ends scopeAfterPureNumericRoster1858 :=
  official_after_even_pure_quota_1858.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_pure_numeric_roster1858)).trans all_iff_ends)

theorem odd9_pure_roster_actual_hit1858 : pureNumericRosterHit1858 9 108 120 := by
  have hr : expected 9 108 120 = 497 := by decide +kernel
  unfold pureNumericRosterHit1858
  rw [hr]
  exact ⟨odd9_108_120_roster1858⟩

theorem odd9_pure_roster_nonempty_cut1858 :
    Strict 9 108 120 ∧ scopeAfterEvenPureQuota1858 9 108 120 ∧
      Cap scopeAfterEvenPureQuota1858 9 108 120 ∧ ¬ scopeAfterPureNumericRoster1858 9 108 120 := by
  obtain ⟨hs,hp,hc⟩ := pure9108120_live_after_even_pure_quota_1858
  exact ⟨hs,hp,hc,fun h => h.2.2 odd9_pure_roster_actual_hit1858⟩

#print axioms valid_pure_numeric_roster1858
#print axioms official_after_pure_numeric_roster_1858
#print axioms odd9_pure_roster_nonempty_cut1858
end RectangularH3.Backwards107
