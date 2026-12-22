import OddSevenGroupedT5Exit0450
import OddFiveCutP300411

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- Actual P31 is already an afterHit of the grouped scope. The infinite
fifth-diagonal branch is therefore literally absent, with no Cap premise. -/
theorem no_odd_seven_t5_p31_0450 {m : ℕ} (hm : 128≤m) :
    ¬ scopeAfterOddFiveBottom0411 7 (2*m+1) (2*m+11) := by
  intro h
  exact h.1.2.2 (grouped_hit_odd_seven_t5_0450 hm)

theorem no_odd_seven_t5_shape_p31_0450 {b c : ℕ}
    (hb : 257≤b) (ho : b%2=1) (hc : c=b+10) :
    ¬ scopeAfterOddFiveBottom0411 7 b c := by
  let m := b/2
  have hm : 128≤m := by dsimp [m];omega
  have he : b=2*m+1 := by dsimp [m];omega
  have hf : c=2*m+11 := by omega
  rw [he,hf]
  exact no_odd_seven_t5_p31_0450 hm

#print axioms no_odd_seven_t5_p31_0450
#print axioms no_odd_seven_t5_shape_p31_0450
end RectangularH3.Backwards107
