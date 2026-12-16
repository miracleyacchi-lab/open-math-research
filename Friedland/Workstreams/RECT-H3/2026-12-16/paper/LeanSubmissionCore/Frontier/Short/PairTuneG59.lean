import JointHardMarksG59
namespace RectangularH3.G59
noncomputable section
variable {ι : Type*} [DecidableEq ι] {a b : ℕ}

/-- One matched pair after choosing old marks from the common hard open.
The donor and recipient quotient tests already fixed may be held fixed
while the reserved leakage is made nonzero.  Both quotient statements
use exactly the actual signed G59 derivatives. -/
theorem matched_pair_tune (y : ι → Fin b → ℂ)
    (D R : Finset ι) (j₀ : ι) (hj : j₀ ∈ D)
    (hnew : y j₀ ∉ Submodule.span ℂ (y '' ((D.erase j₀ : Finset ι) : Set ι)))
    (htop : Submodule.span ℂ (y '' ((D.erase j₀ : Finset ι) : Set ι)) ⊔
      Submodule.span ℂ (y '' (R : Set ι)) = ⊤)
    (i l q : Fin a) (hi : q ≠ i) (c d : Fin a → ℂ) (hc : c q ≠ 0)
    (u : Fin a → Fin b → ℂ) (α F B : ℂ) (hα : α ≠ 0) (hF : F ≠ 0) :
    ∃ H : (Fin b → ℂ) →ₗ[ℂ] ℂ, H (y j₀) = 1 ∧
      (∀ z ∈ Submodule.span ℂ (y '' ((D.erase j₀ : Finset ι) : Set ι)), H z = 0) ∧
      ∃ u' : Fin a → Fin b → ℂ,
      (Submodule.span ℂ (y '' (D : Set ι))).mkQ (derivativeAt i c u') =
        (Submodule.span ℂ (y '' (D : Set ι))).mkQ (derivativeAt i c u) ∧
      (Submodule.span ℂ (y '' (R : Set ι))).mkQ (derivativeAt l d u') =
        (Submodule.span ℂ (y '' (R : Set ι))).mkQ (derivativeAt l d u) ∧
      α * H (derivativeAt i c u') * F + B ≠ 0 := by
  classical
  obtain ⟨w,hwD,hwR,H,hHw,hH,hzero⟩ := common_direction_functional y D R j₀ htop hj hnew
  have hw : H w ≠ 0 := by rw [hHw]; exact one_ne_zero
  obtain ⟨η,hη⟩ := tune_derivative _ _ i l q hi c d hc u w hwD hwR H hw α F B hα hF
  exact ⟨H,hH,hzero,Function.update u q (u q+η • w),hη⟩
#print axioms matched_pair_tune
end
end RectangularH3.G59
