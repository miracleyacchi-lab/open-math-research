import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! FORTYEIGHT §§3–4: exact endpoint test for the mixed-code exit.
The test is phrased without taking roots or using floating-point bounds.
T, A and ρ below may all be divided by the same positive scale. -/

namespace RectangularH3.FortyEight

/-- A successful box check and its comparison with the quantities at a point. -/
structure MixedTest (n : ℕ) (p T A ρ U : ℝ) : Prop where
  positive : 0 < n
  rank : 0 < ρ
  bounds : ∃ ε p₀ T₀ A₀ ρ₀ U₀ : ℝ,
    0 < ε ∧ ε < 1 ∧ 0 < p₀ ∧ p₀ ≤ p ∧ 0 < T₀ ∧ T₀ ≤ T ∧
    A ≤ A₀ ∧ ρ ≤ ρ₀ ∧ U ≤ U₀ ∧ A₀ < ε * T₀ ∧
    (U₀ / (1 - A₀ / (ε * T₀))) ^ n * ρ₀ < (1 - ε) * p₀ * T₀

/-- The same nonnegative fraction z must meet both inequalities at each d.
No uniformity in z as d varies is required. In the application z=v/ρ. -/
theorem mixed_exit {n : ℕ} {p T A ρ U : ℝ}
    (h : MixedTest n p T A ρ U)
    (hg : ∀ d : ℝ, 0 < d → ∃ z : ℝ, 0 ≤ z ∧
      (p * T - d ^ n * ρ) * z ≤ p * A ∧ d * (1 - z) ≤ U) : False := by
  obtain ⟨ε, p₀, T₀, A₀, ρ₀, U₀, he, he1, hp₀, hp, hT₀, hT, hA, hr, hU,
    hsmall, htest⟩ := h.bounds
  have hr₀ := lt_of_lt_of_le h.rank hr
  have hp' := lt_of_lt_of_le hp₀ hp
  have he' := sub_pos.mpr he1
  have ht := mul_pos he hT₀
  have hj := sub_pos.mpr ((div_lt_one ht).mpr hsmall)
  obtain ⟨d, hd, hlo, hhi⟩ := exists_pow_btwn h.positive.ne'
    ((lt_div_iff₀ hr₀).mpr htest) (by positivity)
  have hlow := (div_lt_iff₀ hj).mp (lt_of_pow_lt_pow_left₀ n hd.le hlo)
  have hdρ : d ^ n * ρ < (1 - ε) * p * T₀ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by positivity))
      (lt_of_lt_of_le ((lt_div_iff₀ hr₀).mp hhi)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp he'.le) hT₀.le))
  have hden : p * (ε * T₀) ≤ p * T - d ^ n * ρ := by
    linarith only [hdρ, mul_le_mul_of_nonneg_left hT hp'.le]
  obtain ⟨z, hz, hz₁, hz₂⟩ := hg d hd
  have hbound : z ≤ A₀ / (ε * T₀) := by
    apply (le_div_iff₀ ht).mpr
    apply le_of_mul_le_mul_left _ hp'
    calc p * (z * (ε * T₀)) = p * (ε * T₀) * z := by ring
         _ ≤ (p * T - d ^ n * ρ) * z := mul_le_mul_of_nonneg_right hden hz
         _ ≤ p * A := hz₁
         _ ≤ p * A₀ := mul_le_mul_of_nonneg_left hA hp'.le
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left (sub_le_sub_left hbound 1)
    hd.le).trans (hz₂.trans hU))) hlow

/-- Pass from actual growth and rank cost to the scaled point test. -/
theorem mixed_exit_scaled {n : ℕ} {p T A ρ b P scale : ℝ}
    (hb : 0 < b) (hρ : 0 < ρ) (hs : 0 < scale)
    (h : MixedTest n p (T / scale) (A / scale) (ρ / scale) (P / (b * ρ)))
    (hg : ∀ d : ℝ, 0 < d → ∃ v : ℝ, 0 ≤ v ∧
      p * (T * (v / ρ) - A) ≤ d ^ n * v ∧ b * d * (ρ - v) ≤ P) : False := by
  apply mixed_exit h
  intro d hd
  obtain ⟨v, hv, hg₁, hg₂⟩ := hg d hd
  refine ⟨v / ρ, div_nonneg hv hρ.le, ?_, ?_⟩
  · field_simp
    field_simp at hg₁
    linarith only [hg₁]
  · field_simp
    linarith only [hg₂]

#print axioms mixed_exit
#print axioms mixed_exit_scaled
end RectangularH3.FortyEight
