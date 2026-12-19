import FourOwnerRounding

namespace RectangularH3.FourOwner

open scoped Nat

theorem outer_near5_8_rounding {a b c t : ℕ}
    (hs : Strict a b c) (ha : a ≤ 47) (hb : 400 * a ≤ b)
    (htc : c = L a b + t) (ht₁ : 5 ≤ t) (ht₂ : t ≤ 8) :
    expected a b c = (a * (2 * b + t)) ⌈/⌉ 4 := by
  have ha4 : 4 ≤ a := hs.first
  have h1 : a * t - 1 ≤ 8 * a := by
    have hmul : a * t ≤ a * 8 := Nat.mul_le_mul_left a ht₂
    omega
  have h2 : 2 * a - 4 + t ≤ 98 := by
    omega
  have hw : (a * t - 1) * (2 * a - 4 + t) < 2 * b := by
    have hprod : (a * t - 1) * (2 * a - 4 + t) ≤ 8 * a * 98 :=
      Nat.mul_le_mul h1 h2
    omega
  exact critical_rounding hs htc (by omega) hw

#print axioms outer_near5_8_rounding

end RectangularH3.FourOwner
