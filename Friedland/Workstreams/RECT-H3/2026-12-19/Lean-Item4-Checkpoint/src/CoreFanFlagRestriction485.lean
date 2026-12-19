import CoreFanWeightedNestedGrade379

namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
open scoped TensorProduct
noncomputable section

/-- Reading the next tensor grade inside the current actual coefficient
space preserves its rank in the original ambient tensor. -/
theorem weighted_nested_comap_step485
    {K V S : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    (M : Submodule K (V ⊗[K] S)) (W Z : Submodule K V) (h : W≤Z) :
    let A := M.comap (Z.subtype.rTensor S)
    let B := W.comap Z.subtype
    finrank K ↥(A ⊓ range (B.subtype.rTensor S)) =
      finrank K (M.comap (W.subtype.rTensor S)) := by
  let B := W.comap Z.subtype
  let e : B ≃ₗ[K] W := Submodule.comapSubtypeEquivOfLe h
  have he : Z.subtype.comp B.subtype=W.subtype.comp e.toLinearMap := by ext u; rfl
  have hC : (Z.subtype.rTensor S).comp (B.subtype.rTensor S) =
    (W.subtype.rTensor S).comp (e.toLinearMap.rTensor S) := by
    rw [← LinearMap.rTensor_comp,he,LinearMap.rTensor_comp]
  dsimp only
  rw [fan_weighted_nested_grade_rank379 B (Z.subtype.rTensor S) M,hC]
  let E : (B ⊗[K] S) ≃ₗ[K] (W ⊗[K] S) := TensorProduct.congr e (LinearEquiv.refl K S)
  have hE : e.toLinearMap.rTensor S=E.toLinearMap := by
    apply TensorProduct.ext
    ext v y
    rfl
  rw [hE]
  let F := W.subtype.rTensor S
  let X := M.comap (F.comp E.toLinearMap)
  let Y := M.comap F
  let f : X →ₗ[K] Y := (E.toLinearMap.comp X.subtype).codRestrict Y (fun v => v.property)
  refine (LinearEquiv.ofBijective f ⟨?_,?_⟩).finrank_eq
  · intro x y hxy
    exact Subtype.ext (E.injective (congrArg Subtype.val hxy))
  · intro y
    have hx : E.symm y.val∈X := by
      change F (E (E.symm y.val))∈M
      rw [E.apply_symm_apply]
      exact y.property
    exact ⟨⟨E.symm y.val,hx⟩,Subtype.ext (E.apply_symm_apply y.val)⟩

#print axioms weighted_nested_comap_step485
end
end RectangularH3.FortyEight.SmallWide
