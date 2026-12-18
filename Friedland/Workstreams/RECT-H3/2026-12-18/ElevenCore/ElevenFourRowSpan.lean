import ElevenIntersectionMinors

namespace RectangularH3.ElevenCore

open scoped BigOperators

variable {Y V : Type*} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V]

def fourRowSum (F : Fin 4 → Y →ₗ[ℂ] V) :
    (Fin 4 → Y) →ₗ[ℂ] V :=
  ∑ i, (F i).comp (LinearMap.proj i)

theorem fourRowSum_range (F : Fin 4 → Y →ₗ[ℂ] V) :
    (fourRowSum F).range = ⨆ i, (F i).range := by
  classical
  apply le_antisymm
  · rintro v ⟨y,rfl⟩
    change (∑ i, (F i).comp (LinearMap.proj i)) y ∈ _
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ =>
      (le_iSup (fun i => (F i).range) i) ⟨y i,rfl⟩
  · apply iSup_le
    intro i
    rintro v ⟨y,rfl⟩
    refine ⟨Pi.single i y,?_⟩
    simp [fourRowSum, LinearMap.sum_apply, LinearMap.comp_apply,
      Pi.single_apply, apply_ite, Finset.sum_ite_eq']

theorem fourRowSum_surjective (F : Fin 4 → Y →ₗ[ℂ] V)
    (h : (⨆ i, (F i).range) = ⊤) :
    Function.Surjective (fourRowSum F) := by
  rw [← LinearMap.range_eq_top, fourRowSum_range, h]

/-- The exact lifting operator in ELEVEN section 2. Its coefficient
of lambda is the surjective four-row sum. -/
theorem four_lifting_operator (F : Fin 4 → Y →ₗ[ℂ] V)
    (G : Y →ₗ[ℂ] V) (lam : ℂ) :
    fourRowSum (fun i => G + lam • F i) =
      fourRowSum (fun _ => G) + lam • fourRowSum F := by
  ext y
  simp [fourRowSum, LinearMap.sum_apply, LinearMap.comp_apply,
    Finset.sum_add_distrib, Finset.smul_sum]

#print axioms fourRowSum_surjective
#print axioms four_lifting_operator
end RectangularH3.ElevenCore
