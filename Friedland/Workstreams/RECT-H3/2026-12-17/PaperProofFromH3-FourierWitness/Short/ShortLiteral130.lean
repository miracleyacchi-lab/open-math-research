import ShortSite130
import MainRecurrence129

/-! The actual four-coordinate short conics give exactly the same two
    projected equations as the checked main pivot with the forced eta.
    This avoids a second local recurrence proof. -/
namespace RectangularH3.FortyEight.FourierShort

open scoped BigOperators
noncomputable section

variable {H I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]

private def toPair : V2 ℂ →ₗ[ℂ] ℂ × ℂ :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).prod
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1)

theorem forced_eta_ne_one {u lam : ℂ} (hgap : u-lam ≠ 0) (hlam : lam ≠ 0) :
    u / (u-lam) ≠ 1 := by
  intro h
  have he := (div_eq_iff hgap).mp h
  exact hlam (by linear_combination he)

theorem forced_scale {u lam : ℂ} (hgap : u-lam ≠ 0) (hlam : lam ≠ 0) :
    RectangularH3.FortyEight.Fourier.Main.scale lam (u / (u-lam)) = u-lam := by
  unfold RectangularH3.FortyEight.Fourier.Main.scale
  apply (div_eq_iff (sub_ne_zero.mpr (forced_eta_ne_one hgap hlam).symm)).mpr
  rw [mul_sub, mul_one, mul_comm (u-lam) (u/(u-lam)), div_mul_cancel₀ _ hgap]
  ring

/-- The actual central first-space vectors, after the code coordinate i
    has been read: base marks, extra marks, and Fourier radial copies.
    Their second-axis ownership is not approximated by independent planes. -/
def shortResidual (v β : I → ℂ) (wts γ : P → ℂ) (φ : P → I → ℂ)
    (rad : I → ℂ) (i : I) : V4 ℂ :=
  (∑ k, (β k * (if k = i then 1 else 0)) • b (v k)) +
    (∑ k, (γ k * φ k i) • a (wts k)) + rad i • w

/-- The physical short residual gives the literal main projected column
    with the forced short-conic parameters. -/
theorem shortResidual_to_physicalColumn (u lam : ℂ) (hgap : u - lam ≠ 0)
    (hlam : lam ≠ 0) (v β : I → ℂ) (wts γ : P → ℂ)
    (φ : P → I → ℂ) (rad : I → ℂ) (i : I) :
    toPair (twoLin u lam (shortResidual v β wts γ φ rad i)) =
      RectangularH3.FortyEight.Fourier.Main.physicalColumn lam (u/(u-lam)) u v β wts γ φ rad i := by
  let L : V4 ℂ →ₗ[ℂ] ℂ × ℂ := toPair.comp (twoLin u lam)
  have hB (t : ℂ) : L (b t) = RectangularH3.FortyEight.Fourier.Main.columnMap lam (u/(u-lam)) u (RectangularH3.FortyEight.Fourier.Main.conicB t) := by
    simp [L, toPair, RectangularH3.FortyEight.Fourier.Main.map_conicB, two_B]
  have hA (t : ℂ) : L (a t) = RectangularH3.FortyEight.Fourier.Main.columnMap lam (u/(u-lam)) u (RectangularH3.FortyEight.Fourier.Main.conicA t) := by
    simp [L, toPair, RectangularH3.FortyEight.Fourier.Main.map_conicA _ _ _ _ (forced_eta_ne_one hgap hlam),
      two_A _ _ _ hgap, forced_scale hgap hlam]
  have hW : L w = RectangularH3.FortyEight.Fourier.Main.columnMap lam (u/(u-lam)) u RectangularH3.FortyEight.Fourier.Main.conicInfinity := by
    simp [L, toPair, RectangularH3.FortyEight.Fourier.Main.map_infinity, two_w, forced_scale hgap hlam]
  change L (shortResidual v β wts γ φ rad i) = _
  simp only [shortResidual, map_add, map_sum, map_smul, hB, hA, hW]
  ext <;> simp [RectangularH3.FortyEight.Fourier.Main.physicalColumn, Prod.fst_sum, Prod.snd_sum, mul_ite, Finset.sum_ite_eq', mul_assoc, mul_left_comm, mul_comm]

variable [Fintype H] [DecidableEq H]

/-- Handoff from the actual two-case short site directly to the verified
    chart equation. The only owner an auxiliary virtual pivot was ever
    used for has, in this theorem, its true zero image. -/
theorem physicalChart_of_shortSite (u lam dummy : ℂ) (hgap : u - lam ≠ 0)
    (hlam : lam ≠ 0) (alpha : H → I → ℂ) (own : Option (H × I))
    (coeff : H → I → ℂ) (v β : I → ℂ) (wts γ : P → ℂ)
    (φ : P → I → ℂ) (rad : I → ℂ)
    (hdummy : ∀ h i, own = some (h,i) → lam = dummy)
    (hzero : ∀ i, siteSum u lam dummy alpha own coeff (shortResidual v β wts γ φ rad) i = 0) :
    ∀ i, RectangularH3.FortyEight.Fourier.Main.physicalColumn lam (u/(u-lam)) u v β wts γ φ rad i = (0,0) := by
  intro i
  rw [← shortResidual_to_physicalColumn u lam hgap hlam]
  rw [main_zero_of_projected_sum u lam dummy alpha own coeff
    (shortResidual v β wts γ φ rad) hdummy hzero i]
  exact map_zero toPair

#print axioms shortResidual_to_physicalColumn
#print axioms physicalChart_of_shortSite
end
end RectangularH3.FortyEight.FourierShort
