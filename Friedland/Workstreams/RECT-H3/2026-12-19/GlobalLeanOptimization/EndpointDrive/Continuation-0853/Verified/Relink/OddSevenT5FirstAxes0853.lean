import OddSevenT5FullExceptThreeP310450

namespace RectangularH3.Backwards107

/-- Closing the odd a=7 fifth diagonal inside the non-small-deficit
firstAxes leaf. The one possible old P31 exceptional format has E≤3b. -/
theorem p31_no_odd_seven_t5_first_axes0853 {b c : ℕ}
    (hs : Strict 7 b c) (ho : b%2=1)
    (hc : c=L 7 b+5) (he : 3*b<deficit 7 b c)
    (hp : scopeAfterOddFiveBottom0411 7 b c) : False := by
  have hb := hs.ordered₁
  have hc' : c=b+10 := by unfold L at hc; omega
  obtain ⟨rfl,rfl⟩ := odd_seven_t5_p31_only_three_0450 hb ho hc' hp
  exact (by decide : ¬3*7<deficit 7 7 17) he

#print axioms p31_no_odd_seven_t5_first_axes0853
end RectangularH3.Backwards107
