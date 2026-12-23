import Five812CutP380853
import EvenT5GenericActive0933

namespace RectangularH3.Backwards107

/-- Entire even-width fifth diagonal above the quadratic budget is absent
from the actual current P39 by an old active-permutation Hit. -/
theorem p39_even_t5_generic_width0933 {a b c : ℕ}
    (ha : 7≤a) (he : b%2=0) (hc : c=L a b+5)
    (hp : scopeAfterFive8120853 a b c) : b<6*(a*a) := by
  by_contra! hb
  let m:=b/2
  have hm : 3*(a*a)≤m := by dsimp [m]; omega
  have hB : b=2*m := by dsimp [m]; omega
  have hC : c=2*m+a+3 := by unfold L at hc; omega
  have hp37 : scopeAfterFive10140812 a b c := hp.1.1
  have hp29 : scopeAfterActiveShift0338 a b c := hp37.1.1.1.1.1.1.1.1
  have hhit := even_t5_generic_active_hit0933 ha hm
  rw [←hC,←hB] at hhit
  exact hp29.2.2 hhit

#print axioms p39_even_t5_generic_width0933
end RectangularH3.Backwards107
