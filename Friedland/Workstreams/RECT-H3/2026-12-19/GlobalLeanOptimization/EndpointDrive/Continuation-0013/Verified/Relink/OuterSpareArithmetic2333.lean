import OuterShortExactRank2333
import MidSpareCritical
import Mathlib.Tactic.Ring
namespace RectangularH3.Backwards107
theorem spare_of_expected_owner_multiple2333 {a b c m:Nat}
    (hs:Strict a b c) (hr:expected a b c=a*m) :
    Packet.Multi.Spare.Slice a b c (expected a b c) := by
  have ha := hs.first
  have hab := hs.ordered₁
  have hbc := hs.ordered₂
  obtain ⟨_,_,hceil,_⟩ := Packet.Multi.Spare.ceiling_bounds hs
  change a*b*c ≤ (a+b+c-2)*expected a b c at hceil
  rw [hr] at hceil
  have hD : a+b+c-2=a+L b c := by unfold L; omega
  rw [hD] at hceil
  have hbgt : a*(b*c)≤a*(a*m+m*L b c) := by
    calc
      _ = a*b*c := by ring
      _ ≤ (a+L b c)*(a*m) := hceil
      _ = _ := by ring
  change b*c≤expected a b c+(expected a b c/a)*L b c
  rw [hr,Nat.mul_div_cancel_left m (by omega : 0<a)]
  exact Nat.le_of_mul_le_mul_left hbgt (by omega)

#print axioms spare_of_expected_owner_multiple2333
end RectangularH3.Backwards107
