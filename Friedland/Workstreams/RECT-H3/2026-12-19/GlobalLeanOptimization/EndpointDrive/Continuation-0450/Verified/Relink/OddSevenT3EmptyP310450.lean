import OddSevenGroupedT3Exit0450
import OddFiveCutP300411

namespace RectangularH3.Backwards107
open EarlyTransport46

theorem no_odd_seven_t3_p31_0450 {m : ℕ} (hm : 27≤m) :
    ¬ scopeAfterOddFiveBottom0411 7 (2*m+1) (2*m+9) := by
  intro h
  exact h.1.2.2 (grouped_hit_odd_seven_t3_0450 hm)

theorem no_odd_seven_t3_shape_p31_0450 {b c : ℕ}
    (hb : 55≤b) (ho : b%2=1) (hc : c=b+8) :
    ¬ scopeAfterOddFiveBottom0411 7 b c := by
  let m := b/2
  have hm : 27≤m := by dsimp [m];omega
  have he : b=2*m+1 := by dsimp [m];omega
  have hf : c=2*m+9 := by omega
  rw [he,hf]
  exact no_odd_seven_t3_p31_0450 hm

#print axioms no_odd_seven_t3_p31_0450
#print axioms no_odd_seven_t3_shape_p31_0450
end RectangularH3.Backwards107
