import OddSevenGroupedT3Short0450
import OddSevenT3EmptyP310450

namespace RectangularH3.Backwards107
open EarlyTransport46

theorem no_odd_seven_t3_full_p31_0450 {m : ℕ} (hm : 3≤m) :
    ¬ scopeAfterOddFiveBottom0411 7 (2*m+1) (2*m+9) := by
  by_cases hu : m≤26
  · intro h
    exact h.1.2.2 (grouped_hit_odd_seven_t3_short0450 hm hu)
  · exact no_odd_seven_t3_p31_0450 (by omega)

theorem no_odd_seven_t3_strict_p31_0450 {b c : ℕ}
    (hS : Strict 7 b c) (ho : b%2=1) (hc : c=b+8) :
    ¬ scopeAfterOddFiveBottom0411 7 b c := by
  let m := b/2
  have hb : 7≤b := hS.ordered₁
  have hm : 3≤m := by dsimp [m];omega
  have he : b=2*m+1 := by dsimp [m];omega
  have hf : c=2*m+9 := by omega
  rw [he,hf]
  exact no_odd_seven_t3_full_p31_0450 hm

#print axioms no_odd_seven_t3_full_p31_0450
#print axioms no_odd_seven_t3_strict_p31_0450
end RectangularH3.Backwards107
