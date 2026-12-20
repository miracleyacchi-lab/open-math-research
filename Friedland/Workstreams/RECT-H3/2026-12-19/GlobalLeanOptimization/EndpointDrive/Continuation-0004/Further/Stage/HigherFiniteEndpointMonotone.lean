import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RectangularH3.LowDeficit

def higherRatC₁ (L f E : ℚ) : ℚ := E^2/(L*f)

def higherRatC (L f E D : ℚ) : ℚ :=
  max (higherRatC₁ L f E)
    (max (E+(1+L/D)*(L/f)) (1+(f/L)*(1+L/D)+L/f))

def higherRatSmall (refined : Bool) (L f E D : ℚ) : ℚ :=
  if refined then min (higherRatC L f E D) (max (higherRatC₁ L f E) (E+L+L/D))
  else higherRatC L f E D

def higherRatBig (L f E W D : ℚ) : ℚ :=
  if L≤f ∧ L^3+W*f^2≤f*D*L+W*L^2 then higherRatC₁ L f E else higherRatC L f E D

theorem higher_finite_denominator_mono {L f D₀ D₁ : ℚ}
    (hL : 0<L) (hf : 0<f) (hD : 0<D₀) (hd : D₀≤D₁)
    (E W : ℚ) (refined : Bool) :
    higherRatSmall refined L f E D₁ ≤ higherRatSmall refined L f E D₀ ∧
      higherRatBig L f E W D₁ ≤ higherRatBig L f E W D₀ := by
  have hq : L/D₁ ≤ L/D₀ := div_le_div_of_nonneg_left hL.le hD hd
  have h1 : 1+L/D₁≤1+L/D₀ := by linarith
  have h2 : (1+L/D₁)*(L/f)≤(1+L/D₀)*(L/f) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : (f/L)*(1+L/D₁)≤(f/L)*(1+L/D₀) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hc : higherRatC L f E D₁ ≤ higherRatC L f E D₀ := by
    unfold higherRatC
    apply max_le_max le_rfl
    exact max_le_max (by linarith) (by linarith)
  constructor
  · cases refined
    · simpa [higherRatSmall] using hc
    · have hfine : max (higherRatC₁ L f E) (E+L+L/D₁) ≤
          max (higherRatC₁ L f E) (E+L+L/D₀) := max_le_max le_rfl (by linarith)
      simpa [higherRatSmall] using min_le_min hc hfine
  · have hb : ∀ D, higherRatC₁ L f E ≤ higherRatC L f E D :=
      fun D => le_max_left _ _
    have hg : L≤f ∧ L^3+W*f^2≤f*D₀*L+W*L^2 →
      L≤f ∧ L^3+W*f^2≤f*D₁*L+W*L^2 := by
      intro h
      refine ⟨h.1,?_⟩
      have hp := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd hf.le) hL.le
      linarith [h.2]
    unfold higherRatBig
    by_cases H : L≤f ∧ L^3+W*f^2≤f*D₀*L+W*L^2
    · rw [if_pos H,if_pos (hg H)]
    · rw [if_neg H]
      split
      · exact hb D₀
      · exact hc

#print axioms higher_finite_denominator_mono
end RectangularH3.LowDeficit
