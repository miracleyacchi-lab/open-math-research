import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section

/-! The H chart has two independent third slots.  Two literal radial
rows on each pair kill the column not directly seen by its ordinary
I row. This does not require the H witness to satisfy the G tests. -/

theorem h_pair_slots (p q : ℂ) (hne : p ≠ q)
    (hp hq : Fin 2 → Fin 2 → ℂ)
    (hp0 : ∀ u, hp u 0 = 0) (hq1 : ∀ u, hq u 1 = 0)
    (plus : ∀ d, (hp 0 d + hq 0 d) + p * (hp 1 d + hq 1 d) = 0)
    (minus : ∀ d, (hp 0 d - hq 0 d) + q * (hp 1 d - hq 1 d) = 0) :
    hp = 0 ∧ hq = 0 := by
  have h2 (x y : ℂ) (e₁ : x + p*y = 0) (e₂ : x + q*y = 0) :
      x = 0 ∧ y = 0 := by
    have hzero : (p-q)*y = 0 := by linear_combination e₁ - e₂
    rcases mul_eq_zero.mp hzero with hz | hy
    · exact (hne (sub_eq_zero.mp hz)).elim
    · simp [hy] at e₁
      exact ⟨e₁,hy⟩
  have h₀ := h2 (hq 0 0) (hq 1 0) (by simpa [hp0] using plus 0)
    (by linear_combination -(minus 0) + hp0 0 + q * hp0 1)
  have h₁ := h2 (hp 0 1) (hp 1 1) (by simpa [hq1] using plus 1)
    (by simpa [hq1] using minus 1)
  exact ⟨by ext u d; fin_cases u <;> fin_cases d <;> simp [hp0,h₁.1,h₁.2],
    by ext u d; fin_cases u <;> fin_cases d <;> simp [hq1,h₀.1,h₀.2]⟩

/-- The two remaining radial rows in the odd case are independent
once all paired components, including their contributions to the
spare's dependent middle row, have vanished. -/
theorem h_odd_slots (p q : ℂ) (hne : p ≠ q) (h : Fin 2 → Fin 2 → ℂ)
    (ordinary : ∀ d, h 0 d + p * h 1 d = 0)
    (spare : ∀ d, -(h 0 d) + q * (-(h 1 d)) = 0) : h = 0 := by
  have hz (d : Fin 2) : (p-q) * h 1 d = 0 := by
    linear_combination ordinary d + spare d
  have h1 (d : Fin 2) : h 1 d = 0 :=
    (mul_eq_zero.mp (hz d)).resolve_left (sub_ne_zero.mpr hne)
  have h0 (d : Fin 2) : h 0 d = 0 := by simpa [h1] using ordinary d
  ext u d
  fin_cases u <;> simp [h0,h1]

#print axioms h_pair_slots
#print axioms h_odd_slots
end
end RectangularH3.OneSided
