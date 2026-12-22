import OddNineGroupedT30534
import GapTwoCutP320534

namespace RectangularH3.Backwards107
open EarlyTransport46

theorem no_odd_nine_t3_p32_0534 {m : ℕ} (hm : 111≤m) :
    ¬ scopeAfterEvenFiveBottom0450 9 (2*m+1) (2*m+11) := by
  intro h
  exact h.1.1.2.2 (grouped_hit_odd_nine_t3_0534 hm)

theorem no_odd_nine_t3_shape_p32_0534 {b c : ℕ}
    (hb : 223≤b) (ho : b%2=1) (hc : c=b+10) :
    ¬ scopeAfterEvenFiveBottom0450 9 b c := by
  let m := b/2
  have hm : 111≤m := by dsimp [m];omega
  have he : b=2*m+1 := by dsimp [m];omega
  have hf : c=2*m+11 := by omega
  rw [he,hf]
  exact no_odd_nine_t3_p32_0534 hm

theorem no_odd_nine_t3_p33_0534 {m : ℕ} (hm : 111≤m) :
    ¬ scopeAfterGapTwoOdd0534 9 (2*m+1) (2*m+11) :=
  fun h => no_odd_nine_t3_p32_0534 hm h.1

theorem no_odd_nine_t3_shape_p33_0534 {b c : ℕ}
    (hb : 223≤b) (ho : b%2=1) (hc : c=b+10) :
    ¬ scopeAfterGapTwoOdd0534 9 b c :=
  fun h => no_odd_nine_t3_shape_p32_0534 hb ho hc h.1

#print axioms no_odd_nine_t3_p33_0534
#print axioms no_odd_nine_t3_shape_p33_0534
#print axioms no_odd_nine_t3_p32_0534
#print axioms no_odd_nine_t3_shape_p32_0534
end RectangularH3.Backwards107
