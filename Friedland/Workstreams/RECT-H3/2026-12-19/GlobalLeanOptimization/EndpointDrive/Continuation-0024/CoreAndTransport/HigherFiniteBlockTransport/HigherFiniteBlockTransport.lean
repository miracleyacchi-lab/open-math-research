import HigherFiniteIntervalChecker
import Mathlib.Tactic.Linarith

namespace RectangularH3.LowDeficit

/-- The right edge of a block in E supplies one lower c for the
whole block, with Nat floor exactly as in higher.py. -/
theorem higher_finite_lo_antitone (a b : ℕ) : Antitone (higherFiniteLo a b) := by
  intro E₀ E₁ he
  unfold higherFiniteLo
  apply max_le_max le_rfl
  apply Nat.add_le_add_right
  have hn : (a*b-E₁-1)*(a+b-2) ≤ (a*b-E₀-1)*(a+b-2) := by
    exact Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right (Nat.sub_le_sub_left he _) _)
  have hd : E₀+1 ≤ E₁+1 := Nat.add_le_add_right he 1
  exact (Nat.div_le_div_right hn).trans (Nat.div_le_div_left hd (Nat.succ_pos _))

/-- Exact cleared-denominator transport of every affine-in-D candidate
bound. The additive terms of C2, C3 and the refined SMALL test are
nonnegative; C1 has zero additive term. -/
theorem higher_affine_test_up (a b k D₀ D₁ : ℤ) (hb : 0≤b)
    (hD : 0<D₀) (hD' : D₀≤D₁)
    (h : a*D₀+b≤k*D₀) :
    a*D₁+b≤k*D₁ := by
  have hk : a≤k := by
    by_contra! h'
    have hp := mul_pos (sub_pos.mpr h') hD
    nlinarith only [h,hb,hp]
  have hp := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hD')
  nlinarith only [h,hp]

#print axioms higher_finite_lo_antitone
#print axioms higher_affine_test_up
end RectangularH3.LowDeficit
