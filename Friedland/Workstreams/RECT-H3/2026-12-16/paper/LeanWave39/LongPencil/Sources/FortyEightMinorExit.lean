import FortyEightIncidenceExit
import FortyEightMinorSupport

/-! Alternative to an isotropic frame at the balanced limit. -/
namespace RectangularH3.FortyEight
open Module
variable {a b n N ρ : ℕ}

theorem minor_mixed_data (P C : Fin b → Submodule ℂ (Dual ℂ (Fin a → ℂ)))
    (S : Submodule ℂ (Fin b → Fin a → ℂ)) (owner : Fin N → Fin b)
    (x : Fin N → Fin a → ℂ) (A : Matrix (Fin N) (Fin ρ) ℂ)
    (h : MaximalBases A) (hr : 0 < ρ)
    {Kmax Budget : ℝ}
    (he : OutsideEvaluation owner x (fun j => P j ⊓ C j) (cutSize P C) Kmax n)
    (hf : ∀ j, ∀ f ∈ (P j ⊓ C j : Submodule ℂ (Dual ℂ (Fin a → ℂ))),
      ∀ w ∈ S, f (w j) = 0)
    (hi : (finrank ℂ (incidence S x A) : ℝ) ≤ Budget) :
    MixedData P C owner x (LinearMap.range A.mulVecLin) n Kmax Budget := by
  refine ⟨?_,he,(diagonal_incidence_le S x A _ hf).trans hi⟩
  intro W hw
  have hs : ∀ w ∈ W, ∀ i ∉ codeSupport W, w i = 0 := by
    classical
    intro w hu i hne
    by_contra hz
    exact hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hu,hz⟩)
  have hh := maximal_support h W hw (codeSupport W) hs
  unfold dimR
  rw [Fintype.card_fin,maximal_rank h,← mul_div_assoc,
    div_le_iff₀ (by positivity : (0:ℝ) < ρ),mul_comm _ (ρ:ℝ)]
  exact_mod_cast hh

#print axioms minor_mixed_data
end RectangularH3.FortyEight
