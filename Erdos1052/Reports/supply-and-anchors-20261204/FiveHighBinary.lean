import Std

namespace Erdos1052.FiveHighBinary

def rayLabel (x j : Nat) : Nat := 1 + 2^j * (x-1)

/-- The cleared abundancy cut from the four specified binary-source rows. -/
theorem root_cap (x : Nat)
    (cut : 2^29 * (65*228*262656) * (x-1) <
           (2^28+1) * (128*230*262658) * (x+1)) :
    x < 296 := by
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem composite_within_ten :
    ∀ x : Fin 296, 11 ≤ x.val → x.val % 2 = 1 →
      ∃ j : Fin 10, ∃ d : Fin 12, 1 < d.val ∧
        d.val < rayLabel x.val j.val ∧ rayLabel x.val j.val % d.val = 0 := by
  decide

theorem run_length (x l : Nat) (lo : 11 ≤ x) (hi : x < 296) (odd : x % 2 = 1)
    (allPrime : ∀ j, j ≤ l → ∀ d, d ∣ rayLabel x j → d=1 ∨ d=rayLabel x j) :
    l ≤ 8 := by
  obtain ⟨j, d, dgt, dlt, divs⟩ := composite_within_ten ⟨x,hi⟩ lo odd
  by_cases hl : l ≤ 8
  · exact hl
  · have h := allPrime j.val (by have := j.isLt; omega) d.val (Nat.dvd_of_mod_eq_zero divs)
    change d.val < rayLabel x j.val at dlt
    omega

theorem dyadic_contradiction (a x l h k : Nat) (ha : 28 ≤ a)
    (lo : 11 ≤ x) (odd : x % 2 = 1)
    (cut : 2^29 * (65*228*262656) * (x-1) <
           (2^28+1) * (128*230*262658) * (x+1))
    (allPrime : ∀ j, j ≤ l → ∀ d, d ∣ rayLabel x j → d=1 ∨ d=rayLabel x j)
    (dyadicDiv : 2^h ∣ x+1) (otherCost : k ≤ 11)
    (budget : a+1 = k+l+h) : False := by
  have cap := root_cap x cut
  have short := run_length x l lo cap odd allPrime
  have hmax : h ≤ 8 := by
    by_cases nh : h ≤ 8
    · exact nh
    · have power : 2^9 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0<2) (show 9 ≤ h by omega)
      have bound : 2^h ≤ x+1 := Nat.le_of_dvd (by omega : 0 < x+1) dyadicDiv
      omega
  omega

#print axioms root_cap
#print axioms composite_within_ten
#print axioms run_length
#print axioms dyadic_contradiction

end Erdos1052.FiveHighBinary
