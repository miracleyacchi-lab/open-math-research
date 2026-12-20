import HigherActualT0ScalarLabels
import FiveCoreThirdMarkedRecord

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- The t=0 scalar basis input of the actual joined kernel. Its pure
factor expressions, fixed marks and original spare labels are explicit. -/
theorem higher_zero_scalar_for_join {a p k T : ℕ} (hp : p+1 ≤ a) (hk : k ≤ T)
    (cap : (a-1)*k ≤ (a-(p+1))*T) (m : Fin k ↪ Fin (p+1)) :
    let S := Fin (a-(p+1))
    let I := Fin (p+1) ⊕ S
    let J := (Fin p × Fin k) ⊕ (S × Fin k)
    let y : J → Fin k := Sum.elim Prod.snd Prod.snd
    let x₀ : J → I → ℂ := Sum.elim
      (fun (r,y) => Pi.single (.inl ((m y).succAbove r)) (1:ℂ)) (fun _ => 0)
    ∃ B : Basis (Fin k ⊕ J) ℂ (I → Fin k → ℂ), ∃ spare : J → S,
      (∀ y, B (.inl y) = thirdPureRow (Pi.single (.inl (m y)) 1) (Pi.single y 1)) ∧
      (∀ j, B (.inr j) =
        thirdPureRow ((Pi.single (Sum.inr (spare j)) (1:ℂ) : I → ℂ) + x₀ j) (Pi.single (y j) 1)) := by
  classical
  dsimp only
  let S := Fin (a-(p+1))
  let I := Fin (p+1) ⊕ S
  obtain ⟨raw,hm,hb,hs⟩ := higher_zero_actual_scalar_record hp hk cap m
  choose sp hsp using hb
  let E : (I × Fin k → ℂ) ≃ₗ[ℂ] (I → Fin k → ℂ) :=
    { toFun := fun f i z => f (i,z)
      invFun := fun f p => f p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let B := (raw.reindex (higherT0ScalarLabels (S:=S) m).symm).map E
  let s : (Fin p × Fin k) ⊕ (S × Fin k) → S := Sum.elim (fun (r,y) => sp y r) Prod.fst
  refine ⟨B,s,?_,?_⟩
  · intro y
    funext i z
    simp only [B,Basis.map_apply,Basis.reindex_apply,Equiv.symm_symm]
    change raw (.inl (m y),y) (i,z) = _
    rw [hm]
    simp [thirdPureRow,Pi.single_apply,smul_eq_mul]
  · rintro (⟨r,y⟩ | ⟨s',y⟩)
    · funext i z
      simp only [B,Basis.map_apply,Basis.reindex_apply,Equiv.symm_symm]
      change raw (.inl ((m y).succAbove r),y) (i,z) = _
      rw [hsp]
      simp [s,thirdPureRow,Pi.single_apply,smul_eq_mul,add_comm]
    · funext i z
      simp only [B,Basis.map_apply,Basis.reindex_apply,Equiv.symm_symm]
      change raw (.inr s',y) (i,z) = _
      rw [hs]
      simp [s,thirdPureRow,Pi.single_apply,smul_eq_mul]

#print axioms higher_zero_scalar_for_join
end RectangularH3.LowDeficit
