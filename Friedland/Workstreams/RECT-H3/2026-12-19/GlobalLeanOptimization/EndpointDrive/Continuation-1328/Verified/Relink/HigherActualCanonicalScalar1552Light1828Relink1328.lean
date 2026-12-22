import HigherActualT0SlotRecord1331Light1828
import HigherActualT0ScalarLabelsLight1828
import FiveCoreThirdMarkedRecordRelink1300

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- Actual scalar join basis indexed by the exact physical spare assignment,
not an existential relabeling. The assigned source slot is the first
component of the same frozen physical allocation. -/
theorem higher_actual_canonical_scalar1552
    {a p k T : ℕ} (hp : p+1 ≤ a) (hk : k ≤ T)
    (cap : (a-1)*k ≤ (a-(p+1))*T) (m : Fin k ↪ Fin (p+1)) :
    let S := Fin (a-(p+1))
    let I := Fin (p+1) ⊕ S
    let J := (Fin p × Fin k) ⊕ (S × Fin k)
    let y : J → Fin k := Sum.elim Prod.snd Prod.snd
    let x₀ : J → I → ℂ := Sum.elim
      (fun (r,y) => Pi.single (.inl ((m y).succAbove r)) (1:ℂ)) (fun _ => 0)
    let sp : J → S := fun j => (higherT0PhysicalSlot1331 hp hk cap j).1
    ∃ B : Basis (Fin k ⊕ J) ℂ (I → Fin k → ℂ),
      (∀ y, B (.inl y) = thirdPureRow (Pi.single (.inl (m y)) 1) (Pi.single y 1)) ∧
      (∀ j, B (.inr j) =
        thirdPureRow ((Pi.single (Sum.inr (sp j)) (1:ℂ) : I → ℂ) + x₀ j) (Pi.single (y j) 1)) := by
  classical
  dsimp only
  let S := Fin (a-(p+1))
  let I := Fin (p+1) ⊕ S
  let E : (I × Fin k → ℂ) ≃ₗ[ℂ] (I → Fin k → ℂ) :=
    { toFun := fun f i z => f (i,z)
      invFun := fun f p => f p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let raw := higherZeroScalarBasis (K:=ℂ) (higherZeroAssign hp hk cap m)
  let B := (raw.reindex (higherT0ScalarLabels (S:=S) m).symm).map E
  refine ⟨B,?_,?_⟩
  · intro y
    funext i z
    simp only [B,Basis.map_apply,Basis.reindex_apply,Equiv.symm_symm]
    change raw (.inl (m y),y) (i,z) = _
    dsimp only [raw]
    rw [higher_zero_basis_base]
    have he : higherZeroAssign hp hk cap m (m y) y = none := by simp [higherZeroAssign]
    simp [he,thirdPureRow,Pi.single_apply,smul_eq_mul]
  · rintro (⟨r,y⟩ | ⟨s,y⟩) <;> funext i z
    · simp only [B,Basis.map_apply,Basis.reindex_apply,Equiv.symm_symm]
      change raw (.inl ((m y).succAbove r),y) (i,z) = _
      rw [show raw (.inl ((m y).succAbove r),y) (i,z) = _ from
        higher_zero_basis_physical_slot1331 hp hk cap m y r i z]
      simp [thirdPureRow,Pi.single_apply,smul_eq_mul,add_comm]
    · simp only [B,Basis.map_apply,Basis.reindex_apply,Equiv.symm_symm]
      change raw (.inr s,y) (i,z) = _
      dsimp only [raw]
      rw [higher_zero_basis_spare]
      simp [higherT0PhysicalSlot1331,thirdPureRow,Pi.single_apply,smul_eq_mul]

#print axioms higher_actual_canonical_scalar1552
end RectangularH3.LowDeficit
