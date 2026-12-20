import ThirdDirectFourActualGridNext
import FourAllGapThree106
import ThirdFiveDirectGrid103
import Mathlib.Tactic.IntervalCases
namespace RectangularH3.Backwards107
open scoped Nat

theorem third_four_short_only_axis4_next {a b : ℕ}
    (ha : 4≤a) (hab : a≤b) (hb : b≤16)
    (hf : expected a b (a+b+1) = (a*(2*b+3)) ⌈/⌉ 4) : a=4 := by
  by_contra! hn
  have ha5 : 5≤a := by omega
  have ha16 : a≤16 := hab.trans hb
  have hb5 : 5≤b := ha5.trans hab
  interval_cases a <;> interval_cases b <;> exact (by decide : ¬ (_ = _)) hf

theorem third_gap_axis4_actual_next {b : ℕ} (hb : 4≤b) :
    GridSpan 4 b (4+b+1) (expected 4 b (4+b+1)) :=
  EarlyTransport46.third_gap_four_all106 hb

theorem third_four_all_axes_actual_next {a b c : ℕ} (ha : 4≤a) (hab : a≤b)
    (h : c=a+b+1 ∧ expected a b c=(a*(2*b+3))⌈/⌉4) :
    GridSpan a b c (expected a b c) := by
  rcases h with ⟨rfl,hf⟩
  by_cases hsmall : b≤16
  · obtain rfl := third_four_short_only_axis4_next ha hab hsmall hf
    exact third_gap_axis4_actual_next hab
  by_cases h4 : a=4
  · subst a
    exact third_gap_axis4_actual_next hab
  by_cases h5 : a=5
  · subst a
    exact EarlyTransport46.third_gap_five_direct_grid103 hf
  exact third_direct_four_actual_grid_next ⟨rfl,by omega,by omega,hf⟩

#print axioms third_four_short_only_axis4_next
#print axioms third_gap_axis4_actual_next
#print axioms third_four_all_axes_actual_next
end RectangularH3.Backwards107
