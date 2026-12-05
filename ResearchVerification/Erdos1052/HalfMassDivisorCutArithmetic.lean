import Mathlib

namespace ResearchVerification

/-- Elementary interval used in the two-factor localization. -/
theorem halfMass_interval (z x f : ℚ)
    (hz : 0 < z) (hz' : z ≤ 1/16)
    (_hx : 0 ≤ x) (hx' : x ≤ z/4)
    (hf : 1 ≤ f) (hf' : f ≤ 1+z/3) :
    (1+x)*f < 1+z := by
  have h₁ : (1+x)*f ≤ (1+z/4)*(1+z/3) := by
    apply mul_le_mul <;> linarith
  have h₂ : z*z ≤ z/16 := by
    nlinarith [mul_nonneg (le_of_lt hz) (show 0 ≤ 1/16-z by linarith)]
  nlinarith

/-- Transfer-preserving loss estimate for two cuts. -/
theorem halfMass_loss (z t f : ℚ)
    (hz : 0 < z) (hz' : z ≤ 1/16)
    (ht : 0 ≤ t) (ht' : t ≤ 2*z*z)
    (hf : 1 ≤ f) (hf' : f ≤ 1+z/8) :
    (1+t)*f < 1+z/3 := by
  have h₁ : (1+t)*f ≤ (1+2*z*z)*(1+z/8) := by
    apply mul_le_mul <;> linarith [sq_nonneg z]
  have h₂ : z*z ≤ z/16 := by
    nlinarith [mul_nonneg (le_of_lt hz) (show 0 ≤ 1/16-z by linarith)]
  have h₃ : z*z*z ≤ z*z/16 := by
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1/16-z by linarith)]
  nlinarith

/-- The elementary prime-power cap, with integer variables embedded in ℚ. -/
theorem halfMass_cube (b d q L : ℚ)
    (hb : 0 < b) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hqd : b*q ≤ d) (hL : d < L) :
    b*b*(d*q*q) < L*L*L := by
  have hq' : 0 ≤ b*q := mul_nonneg (le_of_lt hb) hq
  have hL' : 0 < L := lt_of_le_of_lt hd hL
  have h₁ : (b*q)*(b*q) ≤ d*d := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqd) (add_nonneg hd hq')]
  have h₂ : d*((b*q)*(b*q)) ≤ d*(d*d) :=
    mul_le_mul_of_nonneg_left h₁ hd
  have h₃ : d*d ≤ L*L := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hL)) (add_nonneg hd (le_of_lt hL'))]
  have h₄ : d*(d*d) ≤ d*(L*L) := mul_le_mul_of_nonneg_left h₃ hd
  have h₅ : d*(L*L) < L*(L*L) := mul_lt_mul_of_pos_right hL (mul_pos hL' hL')
  calc
    b*b*(d*q*q) = d*((b*q)*(b*q)) := by ring
    _ ≤ d*(d*d) := h₂
    _ ≤ d*(L*L) := h₄
    _ < L*(L*L) := h₅
    _ = L*L*L := by ring

#print axioms halfMass_interval
#print axioms halfMass_loss
#print axioms halfMass_cube

end ResearchVerification
