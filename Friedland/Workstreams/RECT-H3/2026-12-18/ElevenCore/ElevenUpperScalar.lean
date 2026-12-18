import Mathlib

namespace RectangularH3.ElevenCore

theorem upper_small_contact (Q u U : ℚ)
    (hQ : Q ≤ 11/3) (hu : 8/5 ≤ u) (hU : U ≤ 79/74) :
    Q + 1 + max U (1/u) < 6 := by
  have hp : 0 < u := by linarith
  have hi : 1/u ≤ 5/8 := by
    apply (div_le_iff₀ hp).2
    linarith
  have hm : max U (1/u) ≤ 79/74 :=
    max_le hU (hi.trans (by norm_num))
  linarith

theorem upper_concave_charge (u : ℚ)
    (hl : 8/5 ≤ u) (hh : u ≤ 8/3) :
    0 < (74/79)*u - 1 - (14/79)*(u^2-1) := by
  have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)
  nlinarith

theorem upper_large_contact (u : ℚ)
    (hl : 8/5 ≤ u) (hh : u ≤ 8/3) :
    (u+1)^2/u ≤ 121/24 := by
  have hp : 0 < u := by linarith
  apply (div_le_iff₀ hp).2
  have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)
  nlinarith

theorem upper_eta (b : ℚ) (hb : 70 ≤ b) :
    121/24 < 6*(b-10)/(b-5) := by
  have hp : 0 < b-5 := by linarith
  apply (lt_div_iff₀ hp).2
  linarith

theorem upper_reserve_slots (b : ℕ) (hb : 70 ≤ b) :
    6 ≤ (b-6)/4 ∧ 47 ≤ 3*((b-6)/4) := by omega

theorem upper_core_lower (b E : ℕ) (hb : 70 ≤ b)
    (he : 3*b < E) : 3*(b-6) < E-13 := by omega

#print axioms upper_small_contact
#print axioms upper_concave_charge
#print axioms upper_large_contact
#print axioms upper_eta
#print axioms upper_reserve_slots
#print axioms upper_core_lower

end RectangularH3.ElevenCore
