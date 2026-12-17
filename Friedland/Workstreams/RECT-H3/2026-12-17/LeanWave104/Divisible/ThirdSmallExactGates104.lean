import ThirdFourExactTrigger102

namespace RectangularH3.EarlyTransport46
open scoped Nat

/-- These are exact arithmetic cutoffs, not a search over widths. -/
theorem third_five_direct_iff104 (b : Nat) :
    thirdLiteralExpected101 5 b (5+b+1)=(5*(2*b+3)) ⌈/⌉ 4 ↔
    (b%2=0 ∧ 20≤b) ∨ (b%2=1 ∧ 65≤b) := by
  refine (third_four_trigger_iff102 (b:=b) (by decide : 4≤5)).trans ?_
  change 135<(5*(2*b+3)+4-4*((5*(2*b+3)+4-1)/4))*(2*5+2*b-1) ↔ _
  by_cases h : b%2=0
  · have hs : 5*(2*b+3)+4-4*((5*(2*b+3)+4-1)/4)=3 := by omega
    rw [hs]
    omega
  · have hs : 5*(2*b+3)+4-4*((5*(2*b+3)+4-1)/4)=1 := by omega
    rw [hs]
    omega

theorem third_six_direct_iff104 (b : Nat) :
    thirdLiteralExpected101 6 b (6+b+1)=(6*(2*b+3)) ⌈/⌉ 4 ↔ 45≤b := by
  refine (third_four_trigger_iff102 (b:=b) (by decide : 4≤6)).trans ?_
  have hs : 6*(2*b+3)+4-4*((6*(2*b+3)+4-1)/4)=2 := by omega
  change 198<(6*(2*b+3)+4-4*((6*(2*b+3)+4-1)/4))*(2*6+2*b-1) ↔ _
  rw [hs]
  omega

theorem third_seven_direct_iff104 (b : Nat) :
    thirdLiteralExpected101 7 b (7+b+1)=(7*(2*b+3)) ⌈/⌉ 4 ↔
    (b%2=0 ∧ 132≤b) ∨ (b%2=1 ∧ 41≤b) := by
  refine (third_four_trigger_iff102 (b:=b) (by decide : 4≤7)).trans ?_
  change 273<(7*(2*b+3)+4-4*((7*(2*b+3)+4-1)/4))*(2*7+2*b-1) ↔ _
  by_cases h : b%2=0
  · have hs : 7*(2*b+3)+4-4*((7*(2*b+3)+4-1)/4)=1 := by omega
    rw [hs]
    omega
  · have hs : 7*(2*b+3)+4-4*((7*(2*b+3)+4-1)/4)=3 := by omega
    rw [hs]
    omega

theorem third_eight_direct_iff104 (b : Nat) :
    thirdLiteralExpected101 8 b (8+b+1)=(8*(2*b+3)) ⌈/⌉ 4 ↔ 38≤b := by
  refine (third_four_trigger_iff102 (b:=b) (by decide : 4≤8)).trans ?_
  have hs : 8*(2*b+3)+4-4*((8*(2*b+3)+4-1)/4)=4 := by omega
  change 360<(8*(2*b+3)+4-4*((8*(2*b+3)+4-1)/4))*(2*8+2*b-1) ↔ _
  rw [hs]
  omega

#print axioms third_five_direct_iff104
#print axioms third_six_direct_iff104
#print axioms third_seven_direct_iff104
#print axioms third_eight_direct_iff104
end RectangularH3.EarlyTransport46
