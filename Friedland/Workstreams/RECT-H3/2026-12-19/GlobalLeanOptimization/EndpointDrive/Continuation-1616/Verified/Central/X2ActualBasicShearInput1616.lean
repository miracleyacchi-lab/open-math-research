import X2ActualExtraColumnShear1444

namespace RectangularH3.X2
variable {K H B E I : Type*} [Field K] [Fintype B] [Fintype E]
  [AddCommGroup H] [Module K H]

/-- The actual K basic projected columns supply the onto hypothesis of
the physical extra shear without any extension of the label roster or
change of the owner basis. -/
theorem actual_basic_onto_shear_input1616
    (Ui : Submodule K H) (P : H →ₗ[K] (I→K))
    (Psi : (B⊕E→K) ≃ₗ[K] Ui) (s : Finset B)
    (hRank : Function.Surjective (Fintype.linearCombination K (fun l : s =>
      P (Psi (Pi.basisFun K (B⊕E) (.inl l.val)))))) :
    Function.Surjective (fun x : B→K => P (Psi (Sum.elim x (fun _ : E=>0)))) := by
  classical
  let Q : (B→K) →ₗ[K] (B⊕E→K) :=
    { toFun := fun x => Sum.elim x (fun _ : E=>0)
      map_add' := by intros; funext l; cases l <;> simp
      map_smul' := by intros; funext l; cases l <;> simp }
  let L := (P.comp (Ui.subtype.comp Psi.toLinearMap)).comp Q
  have hR : LinearMap.range (Fintype.linearCombination K (fun l : s =>
      P (Psi (Pi.basisFun K (B⊕E) (.inl l.val))))) ≤ LinearMap.range L := by
    rw [Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    refine ⟨Pi.basisFun K B l.val,?_⟩
    have he : Q (Pi.basisFun K B l.val) = Pi.basisFun K (B⊕E) (.inl l.val) := by
      funext x
      cases x with
      | inl b =>
        change (Pi.basisFun K B l.val) b = (Pi.basisFun K (B⊕E) (.inl l.val)) (.inl b)
        simp [Pi.basisFun_apply,Pi.single_apply]
      | inr e =>
        change 0 = (Pi.basisFun K (B⊕E) (.inl l.val)) (.inr e)
        simp [Pi.basisFun_apply]
    change P (Psi (Q (Pi.basisFun K B l.val))) = _
    rw [he]
  have hTop := LinearMap.range_eq_top.mpr hRank
  rw [hTop] at hR
  exact LinearMap.range_eq_top.mp (top_unique hR)

#print axioms actual_basic_onto_shear_input1616
end RectangularH3.X2
