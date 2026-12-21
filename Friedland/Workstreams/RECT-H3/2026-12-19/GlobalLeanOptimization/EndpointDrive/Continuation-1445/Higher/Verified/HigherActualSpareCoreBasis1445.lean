import HigherActualHeightSlots

namespace RectangularH3.LowDeficit
open Module

/-- Complete each actual three-slot spare row in the *same* Y₀ and
take the spare core map zero on the unused basis vectors. This strengthens
the arbitrary extension returned by the slot prescription exactly as
required for the pure horizontal-kernel increment. -/
theorem higher_actual_spare_core_basis1445
    {S Y W : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W]
    (v : S → Y) (hv : LinearIndependent ℂ v)
    (F : S → Y →ₗ[ℂ] W) (scale : ℂ) :
    ∃ (B : Basis (S ⊕ Basis.sumExtendIndex hv) ℂ Y) (G : Y →ₗ[ℂ] W),
      (∀ j, B (.inl j) = v j) ∧
      (∀ j, G (v j) = scale • F j (v j)) ∧
      (∀ j, G (B (.inr j)) = 0) := by
  let B := Basis.sumExtend hv
  let w : S ⊕ Basis.sumExtendIndex hv → W := Sum.elim (fun j => scale • F j (v j)) (fun _ => 0)
  let G : Y →ₗ[ℂ] W := B.constr ℂ w
  have hb (j : S) : B (.inl j) = v j := by
    unfold B Basis.sumExtend
    rw [Basis.reindex_apply, Basis.extend_apply_self]
    rfl
  refine ⟨B,G,hb,fun j => ?_,fun j => ?_⟩
  · exact (congrArg G (hb j).symm).trans (B.constr_basis ℂ w (.inl j))
  · exact B.constr_basis ℂ w (.inr j)

#print axioms higher_actual_spare_core_basis1445
end RectangularH3.LowDeficit
