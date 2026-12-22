import GroupedShiftCutP290411
import GroupedShortA7T40411
import GroupedAffine33450411
import OddT4A7L10Window0338

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- The entire odd-second-axis fourth-diagonal branch at a=7 is absent
from the actual cumulative P30 scope. The large-width end uses its
accepted ancestor cut, not another geometric proof. -/
theorem no_odd_seven_t4_p30_0411 {m : ℕ} (hm : 3≤m) :
    ¬ scopeAfterGroupedShift0411 7 (2*m+1) (2*m+10) := by
  intro h30
  by_cases h12 : m≤12
  · exact h30.2.2 (grouped_hit_odd_t4_a7_short0411 hm h12)
  have h29 : scopeAfterActiveShift0338 7 (2*m+1) (2*m+10) := h30.1
  by_cases h26 : m≤26
  · exact h29.2.2 (active_hit_odd_t4_a7l10_window0338 (by omega) h26)
  by_cases h45 : m≤45
  · exact h30.2.2 (grouped_hit_odd_t4_a7l10_27_45_0411 (by omega) h45)
  have h28 : scopeAfterCyclicShift0338 7 (2*m+1) (2*m+10) := h29.1
  have h27 : scopeAfterNoncyclic79140258 7 (2*m+1) (2*m+10) := h28.1
  have h26' : scopeAfterLowerOddBoundary0225 7 (2*m+1) (2*m+10) := h27.1
  have h25 : scopeAfterEvenOwnerTwoAlt0143 7 (2*m+1) (2*m+10) := h26'.1
  have h24 : scopeAfterEvenSmallShort0058 7 (2*m+1) (2*m+10) := h25.1
  have h23 : scopeAfterFirstAxis5570058 7 (2*m+1) (2*m+10) := h24.1
  have h22 : scopeAfterOddSevenT42333 7 (2*m+1) (2*m+10) := h23.1
  exact h22.2.2 ⟨m,by omega,rfl,rfl,rfl⟩

theorem no_odd_seven_t4_shape_p30_0411 {b c : ℕ}
    (hs : Strict 7 b c) (hb : b%2=1) (hc : c=b+9) :
    ¬ scopeAfterGroupedShift0411 7 b c := by
  have hB : 7≤b := hs.ordered₁
  let m := b/2
  have hm : 3≤m := by dsimp [m]; omega
  have he : b=2*m+1 := by dsimp [m]; omega
  have hf : c=2*m+10 := by omega
  rw [he,hf]
  exact no_odd_seven_t4_p30_0411 hm

#print axioms no_odd_seven_t4_p30_0411
#print axioms no_odd_seven_t4_shape_p30_0411
end RectangularH3.Backwards107
