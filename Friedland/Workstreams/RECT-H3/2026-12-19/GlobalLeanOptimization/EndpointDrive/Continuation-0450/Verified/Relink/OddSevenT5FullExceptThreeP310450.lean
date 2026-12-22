import OddSevenT5EmptyP310450
import OddSevenGroupedT5Short0450
import OddSevenGroupedT5Mid750450Budget

namespace RectangularH3.Backwards107
open EarlyTransport46

theorem grid_odd_seven_t5_except_three_0450 {m : ℕ} (hm : 4≤m) :
    GridSpan 7 (2*m+1) (2*m+11) (expected 7 (2*m+1) (2*m+11)) := by
  by_cases h22 : m≤22
  · exact grid_odd_seven_t5_short0450 hm h22
  by_cases h74 : m≤74
  · exact grid_odd_seven_t5_mid0450 (by omega) h74
  by_cases h127 : m≤127
  · exact grid_odd_seven_t5_high_mid0450 (by omega) h127
  exact grid_odd_seven_t5_0450 (by omega)

theorem no_odd_seven_t5_full_except_three_p31_0450 {m : ℕ} (hm : 4≤m) :
    ¬ scopeAfterOddFiveBottom0411 7 (2*m+1) (2*m+11) := by
  by_cases h22 : m≤22
  · intro h
    exact h.1.2.2 (grouped_hit_odd_seven_t5_short0450 hm h22)
  by_cases h74 : m≤74
  · intro h
    exact h.1.2.2 (grouped_hit_odd_seven_t5_mid0450 (by omega) h74)
  by_cases h127 : m≤127
  · intro h
    exact h.1.2.2 (grouped_hit_odd_seven_t5_high_mid0450 (by omega) h127)
  exact no_odd_seven_t5_p31_0450 (by omega)

theorem odd_seven_t5_p31_only_three_0450 {b c : ℕ} (hb : 7≤b) (ho : b%2=1)
    (hc : c=b+10) (hP : scopeAfterOddFiveBottom0411 7 b c) :
    b=7 ∧ c=17 := by
  let m := b/2
  have hm : 3≤m := by dsimp [m];omega
  have he : b=2*m+1 := by dsimp [m];omega
  have hf : c=2*m+11 := by omega
  have hm3 : m=3 := by
    by_contra h
    have hm4 : 4≤m := by omega
    rw [he,hf] at hP
    exact no_odd_seven_t5_full_except_three_p31_0450 hm4 hP
  omega

#print axioms grid_odd_seven_t5_except_three_0450
#print axioms no_odd_seven_t5_full_except_three_p31_0450
#print axioms odd_seven_t5_p31_only_three_0450
end RectangularH3.Backwards107
