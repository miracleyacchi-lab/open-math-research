import Mathlib.Analysis.Complex.Basic

/-! Quantitative return-product test for the explicit u=1/4 choice. -/
namespace RectangularH3.Fourier129
open scoped BigOperators

theorem product_ne_one_of_norm_le_half {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ι → ℂ) (hm : ∀ i, ‖m i‖ ≤ (1/2 : ℝ)) : (∏ i, m i) ≠ 1 := by
  classical
  have hprod : ‖∏ i, m i‖ ≤ (1/2 : ℝ) ^ Fintype.card ι := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _ : ι, (1/2 : ℝ) :=
        Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hm i)
      _ = _ := by simp
  have hlt : (1/2 : ℝ) ^ Fintype.card ι < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Fintype.card_ne_zero)
  intro h
  rw [h,norm_one] at hprod
  exact (not_lt_of_ge hprod) hlt

theorem wide_propagation_bound (u : ℂ) (w : ℝ)
    (hu : ‖u‖ ≤ (1/4 : ℝ)) (hw : 2 ≤ w) : ‖u * (w : ℂ) / ((w : ℂ)-1)‖ ≤ (1/2 : ℝ) := by
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ w), abs_of_nonneg (by linarith : 0 ≤ w-1)]
  apply (div_le_iff₀ (by linarith : 0 < w-1)).mpr
  have H := mul_le_mul_of_nonneg_right hu (show 0 ≤ w by linarith)
  linarith

theorem short_propagation_bound (u z ell : ℂ) (hu : ‖u‖ ≤ (1/4 : ℝ))
    (hz : ‖z‖ = 1) (hell : 1 ≤ ‖ell‖) : ‖u*u*z/ell‖ ≤ (1/2 : ℝ) := by
  rw [norm_div, norm_mul, norm_mul, hz, mul_one]
  apply (div_le_iff₀ (by linarith : 0 < ‖ell‖)).mpr
  have H : ‖u‖ * ‖u‖ ≤ (1/4 : ℝ)*(1/4 : ℝ) :=
    mul_le_mul hu hu (norm_nonneg _) (by norm_num)
  linarith

#print axioms product_ne_one_of_norm_le_half
#print axioms wide_propagation_bound
#print axioms short_propagation_bound
end RectangularH3.Fourier129
