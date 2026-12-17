import ThirdFourExactTrigger102

namespace RectangularH3.EarlyTransport46
open scoped Nat

theorem third_four_six_width102 {b : Nat}
    (hr : thirdLiteralExpected101 6 b (6+b+1) = (6*(2*b+3)) ⌈/⌉ 4) : 45≤b := by
  have ht := (third_four_trigger_iff102 (a:=6) (b:=b) (by decide)).mp hr
  have hceil : (6*(2*b+3)) ⌈/⌉ 4 = 3*b+5 := by
    change (6*(2*b+3)+4-1)/4 = 3*b+5
    omega
  rw [hceil] at ht
  have hs : 6*(2*b+3)+4-4*(3*b+5)=2 := by omega
  rw [hs] at ht
  omega

theorem third_four_five_width102 {b : Nat}
    (hr : thirdLiteralExpected101 5 b (5+b+1) = (5*(2*b+3)) ⌈/⌉ 4) :
    (b%2=0 ∧ 20≤b) ∨ (b%2=1 ∧ 65≤b) := by
  have ht := (third_four_trigger_iff102 (a:=5) (b:=b) (by decide)).mp hr
  have hceil : (5*(2*b+3)) ⌈/⌉ 4 = (5*(2*b+3)+4-1)/4 := rfl
  rw [hceil] at ht
  by_cases hp : b%2=0
  · left
    have hs : 5*(2*b+3)+4-4*((5*(2*b+3)+4-1)/4)=3 := by omega
    rw [hs] at ht
    exact ⟨hp, by omega⟩
  · right
    have hs : 5*(2*b+3)+4-4*((5*(2*b+3)+4-1)/4)=1 := by omega
    rw [hs] at ht
    exact ⟨by omega, by omega⟩

#print axioms third_four_six_width102
#print axioms third_four_five_width102
end RectangularH3.EarlyTransport46
