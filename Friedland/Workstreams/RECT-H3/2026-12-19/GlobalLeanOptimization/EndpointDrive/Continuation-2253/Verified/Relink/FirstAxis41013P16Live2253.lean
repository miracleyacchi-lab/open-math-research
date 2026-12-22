import FirstAxis41013P13Live2253
import OddFourShortShiftCut2159

namespace RectangularH3.Backwards107
theorem first_axis_41013_p16_live2253 : Strict 4 10 13 ∧ scopeAfterOddFourShortShift2159 4 10 13 ∧
    Cap scopeAfterOddFourShortShift2159 4 10 13 := by
  obtain ⟨hs,h13,hc13⟩ := first_axis_41013_p13_live2253
  have hcap (P : Scope) : Cap P 4 10 13 := fun _ _ => by decide +kernel
  have n14 : ¬odd6ShortShiftHit2159 4 10 13 := by rintro ⟨m,_,_,_,_⟩; omega
  have h14 : scopeAfterOdd6ShortShift2159 4 10 13 := ⟨h13,hc13,n14⟩
  have n15 : ¬oddShortTailHit2159 4 10 13 := by rintro ⟨h,e,m,_,_,_,_,_,_,_,_⟩; omega
  have h15 : scopeAfterOddShortTail2159 4 10 13 := ⟨h14,hcap _,n15⟩
  have n16 : ¬oddFourShortShiftHit2159 4 10 13 := by rintro ⟨h,m,_,_,_,_,_,_⟩; omega
  exact ⟨hs,⟨h15,hcap _,n16⟩,hcap _⟩
#print axioms first_axis_41013_p16_live2253
end RectangularH3.Backwards107
