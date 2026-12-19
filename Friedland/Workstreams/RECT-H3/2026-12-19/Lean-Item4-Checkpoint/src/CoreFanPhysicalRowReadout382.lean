import CoreFanPhysicalRowGauge380

/-! Exact table of the permitted physical record reparametrization.
Its graph blocks are multiplied on the right and all its actual scalar
cells are unchanged. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap
open scoped Matrix
noncomputable section
variable {U B I O : Type*} [DecidableEq U] [DecidableEq I]

def physicalOldRow382 (p : U) : (B → ℂ) →ₗ[ℂ] (U → B ⊕ I → ℂ) where
  toFun x u := if p=u then Sum.elim x 0 else 0
  map_add' := by
    intro x y
    funext u v
    by_cases hu : p=u <;> cases v <;> simp [hu]
  map_smul' := by
    intro a x
    funext u v
    by_cases hu : p=u <;> cases v <;> simp [hu]

def physicalSelectedColumn382 [DecidableEq B] (i : I) : (U → ℂ) →ₗ[ℂ] (U → B ⊕ I → ℂ) where
  toFun x u v := if v=Sum.inr i then x u else 0
  map_add' := by
    intro x y
    funext u v
    cases v <;> rename_i j
    · simp
    · by_cases h : j=i <;> simp [h]
  map_smul' := by
    intro a x
    funext u v
    cases v <;> rename_i j
    · simp
    · by_cases h : j=i <;> simp [h]

omit [DecidableEq I] in
theorem physical_row_gauge_old382
    (A : U → (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (p : U) :
    (physicalRowGauge380 A).toLinearMap.comp (physicalOldRow382 (I:=I) p) =
      (physicalOldRow382 p).comp (A p).toLinearMap := by
  ext x u v
  cases v with
  | inl j =>
    change A u (((physicalOldRow382 (I:=I) p) x u) ∘ Sum.inl) j = _
    by_cases hu : p=u
    · subst u
      have he : ((physicalOldRow382 (I:=I) p) x p) ∘ Sum.inl = x := by
        funext j
        simp [physicalOldRow382]
      rw [he]
      simp [physicalOldRow382]
    · have he : ((physicalOldRow382 (I:=I) p) x u) ∘ Sum.inl = 0 := by
        funext j
        simp [physicalOldRow382,hu]
      rw [he,map_zero]
      simp [physicalOldRow382,hu]
  | inr j =>
    change physicalOldRow382 p x u (.inr j) = physicalOldRow382 p (A p x) u (.inr j)
    by_cases hu : p=u <;> simp [physicalOldRow382,hu]

omit [DecidableEq U] in
theorem physical_row_gauge_scalar382 [DecidableEq B]
    (A : U → (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (i : I) :
    (physicalRowGauge380 A).toLinearMap.comp (physicalSelectedColumn382 i) =
      physicalSelectedColumn382 i := by
  ext x u v
  cases v with
  | inl j =>
    change A u (((physicalSelectedColumn382 i) x u) ∘ Sum.inl) j = _
    have he : ((physicalSelectedColumn382 (B:=B) i) x u) ∘ Sum.inl = 0 := by
      funext j
      simp [physicalSelectedColumn382]
    rw [he,map_zero]
    simp [physicalSelectedColumn382]
  | inr j => rfl

omit [DecidableEq I] in
theorem physical_row_gauge_private_matrix382 [Fintype B] [DecidableEq B] [Fintype O]
    (A : U → (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (p : U)
    (F : (U → B ⊕ I → ℂ) →ₗ[ℂ] (O → ℂ)) :
    (((F.comp (physicalRowGauge380 A).toLinearMap).comp
      (physicalOldRow382 p))).toMatrix' =
      (F.comp (physicalOldRow382 p)).toMatrix' * (A p).toLinearMap.toMatrix' := by
  rw [LinearMap.comp_assoc, physical_row_gauge_old382, ← LinearMap.comp_assoc,
    LinearMap.toMatrix'_comp]

#print axioms physical_row_gauge_scalar382
#print axioms physical_row_gauge_private_matrix382
end
end RectangularH3.FortyEight.SmallWide
