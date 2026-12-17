import MainPivot129

/-! The literal residual after physical column elimination, normalized by the
    common nonzero infinity image. This is the input of the Fourier change of basis. -/
namespace RectangularH3.FortyEight.Fourier.Main
open scoped BigOperators
noncomputable section

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]

def normalizedExtra (η : ℂ) (w γ : K → ℂ) (k : K) : ℂ :=
  (w k - η) * γ k

omit [Fintype I] [DecidableEq I] in
theorem extraFirst_scale (lam η : ℂ) (w γ : K → ℂ) (φ : K → I → ℂ) (i : I) :
    extraFirst φ (extraWeight lam η w γ) i =
      scale lam η * extraFirst φ (normalizedExtra η w γ) i := by
  unfold extraFirst
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold extraWeight normalizedExtra
  ring

omit [Fintype I] [DecidableEq I] in
theorem extraLast_scale (lam η : ℂ) (w γ : K → ℂ) (φ : K → I → ℂ) (i : I) :
    extraLast φ w (extraWeight lam η w γ) i =
      scale lam η * extraLast φ w (normalizedExtra η w γ) i := by
  unfold extraLast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold extraWeight normalizedExtra
  ring

/-- The actual coded main-column kernel implies the two exact recurrence
    equations in coordinate-code basis, prior to Fourier expansion. -/
theorem physicalColumn_recurrence (lam η u : ℂ) (v β : I → ℂ) (w γ : K → ℂ)
    (φ : K → I → ℂ) (rad : I → ℂ) (hlam : lam ≠ 0) (hη : η ≠ 1)
    (hp : ∀ i, 1 - u * v i ≠ 0)
    (hzero : ∀ i, physicalColumn lam η u v β w γ φ rad i = (0, 0)) :
    ∃ h : I → ℂ, ∀ i,
      h i = u * v i * h i + extraFirst φ (normalizedExtra η w γ) i ∧
      rad i = h i - extraLast φ w (normalizedExtra η w γ) i := by
  let h (i : I) := extraFirst φ (normalizedExtra η w γ) i / (1 - u * v i)
  refine ⟨h, ?_⟩
  intro i
  have hmul : h i * (1 - u * v i) = extraFirst φ (normalizedExtra η w γ) i :=
    div_mul_cancel₀ _ (hp i)
  have hh := ((physicalColumn_zero_iff lam η u v β w γ φ rad i hη (hp i)).mp (hzero i)).2
  rw [extraFirst_scale, extraLast_scale, mul_div_assoc, ← mul_sub] at hh
  refine ⟨?_, mul_left_cancel₀ (scale_ne_zero hlam hη) hh⟩
  linear_combination hmul

/-- Once the normalized extra coefficients have vanished, the pivot
    theorem and physical zero masks recover both families of true
    coefficients. This does not assume the actual arm rank. -/
theorem physicalCoefficients_of_normalized_zero (lam η u : ℂ)
    (v β : I → ℂ) (w γ : K → ℂ) (φ : K → I → ℂ) (rad : I → ℂ)
    (hlam : lam ≠ 0) (hη : η ≠ 1) (hp : ∀ i, 1 - u * v i ≠ 0)
    (hβowner : ∀ i, v i = lam → β i = 0)
    (hγowner : ∀ k, w k = η → γ k = 0)
    (hphys : ∀ i, physicalColumn lam η u v β w γ φ rad i = (0, 0))
    (hz : ∀ k, normalizedExtra η w γ k = 0) :
    β = 0 ∧ γ = 0 ∧ rad = 0 := by
  have hw (k : K) : extraWeight lam η w γ k = 0 := by
    calc
      _ = scale lam η * normalizedExtra η w γ k := by
        simp only [extraWeight, normalizedExtra, mul_assoc]
      _ = 0 := by rw [hz, mul_zero]
  have hx (i : I) : extraFirst φ (extraWeight lam η w γ) i = 0 := by
    simp [extraFirst, hw]
  have hy (i : I) : extraLast φ w (extraWeight lam η w γ) i = 0 := by
    simp [extraLast, hw]
  have hslot (i : I) : baseWeight lam v β i = 0 ∧ scale lam η * rad i = 0 := by
    have e := (physicalColumn_zero_iff lam η u v β w γ φ rad i hη (hp i)).mp (hphys i)
    simpa only [hx, hy, neg_zero, zero_div, sub_zero] using e
  obtain ⟨hb,hg⟩ := recover_physical_coefficients lam η v β w γ hlam hη hβowner hγowner
    (fun i => (hslot i).1) hw
  refine ⟨hb,hg,?_⟩
  funext i
  exact (mul_eq_zero.mp (hslot i).2).resolve_left (scale_ne_zero hlam hη)

#print axioms physicalColumn_recurrence
#print axioms physicalCoefficients_of_normalized_zero
end
end RectangularH3.FortyEight.Fourier.Main
