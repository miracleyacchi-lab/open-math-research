import X2PrimaryIncidence0857
import Mathlib.LinearAlgebra.Dimension.Free

namespace RectangularH3.X2
open Module LinearMap

variable {b n d : ℕ} {K : Type*} [Field K]

/-- Preserve the prescribed next-owner combinations, while extending the
remaining next directions onto the actual outside quotient of the current
owner. The next basis itself need not have been recoverable from an
earlier existential statement. -/
theorem near_next_bank_extend1237
    (U : Submodule K (Fin b → K)) (v : Fin d → Fin n → K)
    (F : (Fin n → K) →ₗ[K] (Fin b → K))
    (hBudget : b + d ≤ finrank K U + n) :
    ∃ F' : (Fin n → K) →ₗ[K] (Fin b → K),
      (∀ l, F' (v l) = F (v l)) ∧ U ⊔ LinearMap.range F' = ⊤ := by
  classical
  let S := Submodule.span K (Set.range v)
  obtain ⟨S',hS⟩ := Submodule.exists_isCompl S
  obtain ⟨U',hU⟩ := Submodule.exists_isCompl U
  have hSumS := Submodule.finrank_add_eq_of_isCompl hS
  have hSumU := Submodule.finrank_add_eq_of_isCompl hU
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hSumS hSumU
  have hSd : finrank K S ≤ d := by
    change finrank K (Submodule.span K (Set.range v)) ≤ d
    exact (finrank_range_le_card v).trans_eq (Fintype.card_fin d)
  have hle : finrank K U' ≤ finrank K S' := by omega
  obtain ⟨inU,hinU⟩ := finrank_le_iff_exists_linearMap.mp hle
  obtain ⟨outU,houtU⟩ := inU.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinU)
  have honto : Function.Surjective outU := by
    intro u
    exact ⟨inU u, congrFun (congrArg DFunLike.coe houtU) u⟩
  let F' := F.comp (S.projection S' hS) +
    U'.subtype.comp (outU.comp (S'.projectionOnto S hS.symm))
  refine ⟨F', ?_, ?_⟩
  · intro l
    let t : S := ⟨v l, Submodule.subset_span ⟨l,rfl⟩⟩
    change F' (t : Fin n → K) = F (t : Fin n → K)
    simp [F', Submodule.projection_apply_left, Submodule.projectionOnto_apply_right]
  · have hUR : U' ≤ LinearMap.range F' := by
      intro x hx
      let x' : U' := ⟨x,hx⟩
      obtain ⟨u,hu⟩ := honto x'
      refine ⟨(u : Fin n → K),?_⟩
      simp [F', Submodule.projection_apply_right, Submodule.projectionOnto_apply_left, hu, x']
    apply top_unique
    rw [← hU.sup_eq_top]
    exact sup_le_sup_left hUR U

#print axioms near_next_bank_extend1237
end RectangularH3.X2
