import ThirdShiftRoute102
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

theorem directFour_ceil_cover102 {M f : Nat} (hf : 0 < f) : M ≤ ((M+f-1)/f)*f := by
  have h₁ := Nat.mod_add_div' (M+f-1) f
  have h₂ := Nat.mod_lt (M+f-1) hf
  omega

theorem directFour_ceil_width102 {M m e f : Nat} (hf : 0 < f) (hfe : f ≤ e) (hM : M ≤ m+1) :
    (M+e-1)/e ≤ (m+1+f-1)/f := by
  let q := (m+1+f-1)/f
  have he : 0 < e := hf.trans_le hfe
  have hc : m+1 ≤ q*f := directFour_ceil_cover102 hf
  have hm : M ≤ q*e := hM.trans (hc.trans (Nat.mul_le_mul_left q hfe))
  change (M+e-1)/e ≤ q
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul he).mpr
  rw [Nat.succ_mul]
  omega

theorem directFour_load_six_slots102 {m M K e d : Nat} (hm : 9 ≤ m) (hM : M ≤ m+1)
    (hK : m-2 ≤ K) (he : 6 ≤ e) (hd : d ≤ 2) : (d+1)*((M+e-1)/e) ≤ K := by
  have hq := directFour_ceil_width102 (by decide : 0 < 6) he hM
  have hp := Nat.mul_le_mul (show d+1≤3 by omega) hq
  omega

theorem directFour_load_five_slots102 {m M K e d : Nat} (hm : 13 ≤ m) (hM : M ≤ m+1)
    (hK : m-2 ≤ K) (he : 5 ≤ e) (hd : d ≤ 2) : (d+1)*((M+e-1)/e) ≤ K := by
  have hq := directFour_ceil_width102 (by decide : 0 < 5) he hM
  have hp := Nat.mul_le_mul (show d+1≤3 by omega) hq
  omega

/-- An actual shifted receiver receives one class only. Compute its full
weighted slot sum, including all other (zero) classes. -/
theorem third_shift_weighted_slot102 {I J : Type} [DecidableEq J] [Fintype J]
    (ρ : I ≃ I) (M : I → Nat) (d : I → J) (w : J → Nat) (g : I) {e : Nat}
    (he : 0 < e) :
    (∑ j, (w j+1)*((thirdShiftQuota102 ρ M d j g+e-1)/e)) =
      (w (d (ρ.symm g))+1)*((M (ρ.symm g)+e-1)/e) := by
  rw [Finset.sum_eq_single (d (ρ.symm g))]
  · simp [thirdShiftQuota102]
  · intro j _ hj
    have hz : (e-1)/e = 0 := Nat.div_eq_of_lt (by omega)
    simp [thirdShiftQuota102, Ne.symm hj, hz]
  · simp

theorem third_shift_weighted_delivery102 {I J : Type} [DecidableEq J] [Fintype J]
    (ρ : I ≃ I) (M : I → Nat) (d : I → J) (w : J → Nat) (g : I) :
    (∑ j, w j*thirdShiftQuota102 ρ M d j g) = w (d (ρ.symm g))*M (ρ.symm g) := by
  rw [Finset.sum_eq_single (d (ρ.symm g))]
  · simp [thirdShiftQuota102]
  · intro j _ hj
    simp [thirdShiftQuota102, Ne.symm hj]
  · simp

#print axioms directFour_load_six_slots102
#print axioms directFour_load_five_slots102
#print axioms third_shift_weighted_slot102
#print axioms third_shift_weighted_delivery102
end RectangularH3.EarlyTransport46
