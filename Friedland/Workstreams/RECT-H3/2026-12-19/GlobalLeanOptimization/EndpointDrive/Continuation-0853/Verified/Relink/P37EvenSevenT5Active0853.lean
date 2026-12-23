import Five1014CutP360812
import EvenSevenT5Active0853

namespace RectangularH3.Backwards107

/-- New arbitrary-width witness consumed by the literal older active
permutation Hit in actual P37. The remaining even fifth diagonal is finite
width; no claim that every narrower point is live. -/
theorem p37_even_seven_t5_width0853 {b c : ℕ}
    (he : b%2=0) (hc : c=L 7 b+5)
    (hp : scopeAfterFive10140812 7 b c) : b<82 := by
  by_contra! hb
  let m:=b/2
  have hm : 41≤m := by dsimp [m]; omega
  have hB : b=2*m := by dsimp [m]; omega
  have hC : c=2*m+10 := by unfold L at hc; omega
  have hp29 : scopeAfterActiveShift0338 7 b c := hp.1.1.1.1.1.1.1.1
  have hhit := even_seven_t5_active_hit0853 hm
  rw [←hC,←hB] at hhit
  exact hp29.2.2 hhit

#print axioms p37_even_seven_t5_width0853
end RectangularH3.Backwards107
