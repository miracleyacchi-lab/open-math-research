import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RectangularH3.LowDeficit.NormalizedEndpoint

def higherRatNormalizedC1 (L f E : ℚ) : ℚ := E^2/(L*f)


def higherRatNormalizedC (L f E D : ℚ) : ℚ :=
  max (higherRatNormalizedC1 L f E)
    (max (E/L+(1+L/D)*(L/f)) (1+(f/L)*(1+L/D)+L/f))

def higherRatNormalizedSmall (refined : Bool) (L f E D : ℚ) : ℚ :=
  if refined then min (higherRatNormalizedC L f E D) (max (higherRatNormalizedC1 L f E) (E/L+1+L/D))
  else higherRatNormalizedC L f E D

def higherRatNormalizedBig (L f E W D : ℚ) : ℚ :=
  if L≤f ∧ L^3+W*f^2≤f*D*L+W*L^2 then higherRatNormalizedC1 L f E else higherRatNormalizedC L f E D

theorem higher_finite_normalized_denominator_mono {L f D₀ D₁ : ℚ}
    (hL : 0<L) (hf : 0<f) (hD : 0<D₀) (hd : D₀≤D₁)
    (E W : ℚ) (refined : Bool) :
    higherRatNormalizedSmall refined L f E D₁ ≤ higherRatNormalizedSmall refined L f E D₀ ∧
      higherRatNormalizedBig L f E W D₁ ≤ higherRatNormalizedBig L f E W D₀ := by
  have hq : L/D₁ ≤ L/D₀ := div_le_div_of_nonneg_left hL.le hD hd
  have h1 : 1+L/D₁≤1+L/D₀ := by linarith
  have h2 : (1+L/D₁)*(L/f)≤(1+L/D₀)*(L/f) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : (f/L)*(1+L/D₁)≤(f/L)*(1+L/D₀) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hc : higherRatNormalizedC L f E D₁ ≤ higherRatNormalizedC L f E D₀ := by
    unfold higherRatNormalizedC
    apply max_le_max le_rfl
    exact max_le_max (by linarith) (by linarith)
  constructor
  · cases refined
    · simpa [higherRatNormalizedSmall] using hc
    · have hfine : max (higherRatNormalizedC1 L f E) (E/L+1+L/D₁) ≤
          max (higherRatNormalizedC1 L f E) (E/L+1+L/D₀) := max_le_max le_rfl (by linarith)
      simpa [higherRatNormalizedSmall] using min_le_min hc hfine
  · have hb : ∀ D, higherRatNormalizedC1 L f E ≤ higherRatNormalizedC L f E D :=
      fun D => le_max_left _ _
    have hg : L≤f ∧ L^3+W*f^2≤f*D₀*L+W*L^2 →
      L≤f ∧ L^3+W*f^2≤f*D₁*L+W*L^2 := by
      intro h
      refine ⟨h.1,?_⟩
      have hp := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd hf.le) hL.le
      linarith [h.2]
    unfold higherRatNormalizedBig
    by_cases H : L≤f ∧ L^3+W*f^2≤f*D₀*L+W*L^2
    · rw [if_pos H,if_pos (hg H)]
    · rw [if_neg H]
      split
      · exact hb D₀
      · exact hc

#print axioms higher_finite_normalized_denominator_mono
theorem higher_c1_normalize (L f E D : ℚ) (hL : 0<L) (hf : 0<f) (hD : 0<D) :
    E*E*D/(L*f*D) = higherRatNormalizedC1 L f E ∧
    higherRatNormalizedC1 L f E = (E/L)^2/(f/L) := by
  unfold higherRatNormalizedC1
  constructor <;> field_simp [hL.ne',hf.ne',hD.ne']

theorem higher_scalar_terms_normalize (L f E D : ℚ) (hL : 0<L) (hf : 0<f) (hD : 0<D) :
    (E*f*D+(L+D)*L*L)/(L*f*D) = E/L+(1+L/D)*(L/f) ∧
    (L*f*D+f*f*(L+D)+L*L*D)/(L*f*D) = 1+(f/L)*(1+L/D)+L/f ∧
    ((E+L)*f*D+L*L*f)/(L*f*D) = E/L+1+L/D := by
  refine ⟨?_,?_,?_⟩ <;> field_simp [hL.ne',hf.ne',hD.ne'] <;> ring

theorem higher_common_norm (L f E D : ℚ) (hL : 0<L) (hf : 0<f) (hD : 0<D) :
    max (E*E*D) (max (E*f*D+(L+D)*L*L) (L*f*D+f*f*(L+D)+L*L*D)) / (L*f*D) =
      higherRatNormalizedC L f E D := by
  obtain ⟨h₂,h₃,_⟩ := higher_scalar_terms_normalize L f E D hL hf hD
  rw [← max_div_div_right (by positivity : 0 ≤ L*f*D),
      ← max_div_div_right (by positivity : 0 ≤ L*f*D),
      (higher_c1_normalize L f E D hL hf hD).1,h₂,h₃]
  rfl

#print axioms higher_c1_normalize
#print axioms higher_scalar_terms_normalize
#print axioms higher_common_norm
theorem higher_small_norm (L f E D : ℚ) (hL : 0<L) (hf : 0<f) (hD : 0<D)
    (refined : Bool) :
    let den := L*f*D
    let C₁ := E*E*D
    let C := max C₁ (max (E*f*D+(L+D)*L*L) (L*f*D+f*f*(L+D)+L*L*D))
    (if refined then min C (max C₁ ((E+L)*f*D+L*L*f)) else C) / den =
      higherRatNormalizedSmall refined L f E D := by
  cases refined
  · exact higher_common_norm L f E D hL hf hD
  · simp only [if_true, higherRatNormalizedSmall]
    rw [← min_div_div_right (by positivity : 0 ≤ L*f*D),
        higher_common_norm L f E D hL hf hD,
        ← max_div_div_right (by positivity : 0 ≤ L*f*D),
        (higher_c1_normalize L f E D hL hf hD).1,
        (higher_scalar_terms_normalize L f E D hL hf hD).2.2]

#print axioms higher_small_norm
theorem higher_big_norm (L f E W D : ℚ) (hL : 0<L) (hf : 0<f) (hD : 0<D) :
    let den := L*f*D
    let C₁ := E*E*D
    let C := max C₁ (max (E*f*D+(L+D)*L*L) (L*f*D+f*f*(L+D)+L*L*D))
    (if L≤f ∧ L^3+W*f^2≤f*D*L+W*L^2 then C₁ else C) / den =
      higherRatNormalizedBig L f E W D := by
  dsimp only
  unfold higherRatNormalizedBig
  split
  · exact (higher_c1_normalize L f E D hL hf hD).1
  · exact higher_common_norm L f E D hL hf hD

#print axioms higher_big_norm
theorem higher_condition_three_norm (L f W D : ℚ) (hL : 0<L) (_hD : 0<D) :
    (W/L)*((f/L)^2-1) ≤ (f/L)/(L/D)-1 ↔
      L^3+W*f^2 ≤ f*D*L+W*L^2 := by
  have hLp : 0<L^3 := pow_pos hL 3
  rw [← mul_le_mul_iff_left₀ hLp]
  have hleft : W/L*((f/L)^2-1)*L^3 = W*(f^2-L^2) := by
    field_simp
  have hright : ((f/L)/(L/D)-1)*L^3 = f*D*L-L^3 := by
    field_simp
  rw [hleft,hright]
  constructor <;> intro h <;> linarith only [h]

#print axioms higher_condition_three_norm
end RectangularH3.LowDeficit.NormalizedEndpoint
