import Mathlib

/-! Elementary arithmetic consequences of cyclotomic parity for Erdős 1052.
No forest construction or Graham theorem is formalized in this file.
Candidate only; Lean is not installed in the authoring environment. -/

namespace Erdos1052CyclotomicParity

/-- If the geometric lower bound holds, the forced-leaf abundance gap follows. -/
theorem forced_leaf_gap (x W : ℚ) (hx : 0 < x) (hxb : x ≤ 1/4)
    (hW : 1+x-x^3/(1-x) ≤ W) : 1+(11/12)*x ≤ W := by
  have hd : 0 < 1-x := by linarith
  have h1 : x*x ≤ x/4 := by nlinarith [mul_nonneg (le_of_lt hx) (sub_nonneg.mpr hxb)]
  have h2 : x*x ≤ (1-x)/12 := by nlinarith
  have h3 : x^3 ≤ (x/12)*(1-x) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (le_of_lt hx)]
  have h4 : x^3/(1-x) ≤ x/12 := (div_le_iff₀ hd).2 h3
  linarith

/-- Upper bound if the special leaf is absent, in cross-multiplied form. -/
theorem missing_leaf_contradiction (x W : ℚ) (hx : 0 < x) (hxb : x ≤ 1/4)
    (hl : 1+(11/12)*x ≤ W) (hu : W*(1-(2/3)*x) ≤ 1) : False := by
  have hd : 0 ≤ 1-(2/3)*x := by linarith
  have hm := mul_le_mul_of_nonneg_right hl hd
  have hs : x*x ≤ x/4 := by nlinarith [mul_nonneg (le_of_lt hx) (sub_nonneg.mpr hxb)]
  nlinarith only [hm, hs, hu, hx]

/-- Even-parity packets with W≤5/4 cannot coexist with a separate 3 vertex. -/
theorem even_parity_conflict (W Fp : ℚ) (hW : 0 < W) (hWu : W ≤ 5/4)
    (hF : Fp*W = 2) (hFp : 0 < Fp) (hglobal : (4/3)*Fp < 2) : False := by
  have hm := mul_le_mul_of_nonneg_left hWu (le_of_lt hFp)
  nlinarith

/-- A base with charge one cannot have abundance between 4/3 and 2. -/
theorem base_charge_one_low (x Fp : ℚ) (hx : 0 ≤ x) (hF : Fp*(1+x) ≤ 5/4)
    (hFp : 4/3 ≤ Fp) : False := by
  have hm := mul_nonneg hx (show 0 ≤ Fp by linarith)
  nlinarith

theorem base_charge_one_high (x Fp : ℚ) (hx : 0 ≤ x) (hxu : x ≤ 1/16)
    (hF : 5/2 ≤ Fp*(1+x)) (hFp : 0 ≤ Fp) (hglobal : Fp < 2) : False := by
  have hm := mul_le_mul_of_nonneg_left hxu hFp
  nlinarith

/-- Last step of the quadratic divisor estimate. -/
theorem quadratic_divisor_bound (k P tau : ℕ) (heq : tau = (k+1)+P)
    (h : 4*P ≤ k^2) : 4*tau ≤ (k+2)^2 := by
  nlinarith only [heq, h]

#print axioms forced_leaf_gap
#print axioms missing_leaf_contradiction
#print axioms even_parity_conflict
#print axioms base_charge_one_low
#print axioms base_charge_one_high
#print axioms quadratic_divisor_bound

end Erdos1052CyclotomicParity
