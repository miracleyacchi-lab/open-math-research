import HigherFixedGaugeRetainedPullback1600

namespace RectangularH3.LowDeficit
open MvPolynomial

private def crossEquiv1759 {H H' : Type} (e : H ≃ H') :
    HigherCrossCell H ≃ HigherCrossCell H' where
  toFun p := ⟨(e p.val.1,e p.val.2),fun h => p.property (e.injective h)⟩
  invFun p := ⟨(e.symm p.val.1,e.symm p.val.2),fun h => p.property (e.symm.injective h)⟩
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)

def higherScalarOwnerRename1759 {H H' I : Type} {E : ℕ} (e : H ≃ H') :
    HigherScalarCell1600 H I E ≃ HigherScalarCell1600 H' I E :=
  (Equiv.sumCongr ((Equiv.refl I).prodCongr e) (crossEquiv1759 e)).prodCongr (Equiv.refl _)

def higherRetainedOwnerRename1759 {H H' I J : Type} {E : ℕ} (e : H ≃ H') :
    HigherCellAtom H I J E ≃ HigherCellAtom H' I J E :=
  (Equiv.sumCongr (e.prodCongr (Equiv.refl J))
    (Equiv.sumCongr ((Equiv.refl I).prodCongr e) (crossEquiv1759 e))).prodCongr (Equiv.refl _)

theorem higherRetainedOwnerRename_symm1759 {H H' I J : Type} {E : ℕ}
    (e : H ≃ H') :
    higherRetainedOwnerRename1759 (I:=I) (J:=J) (E:=E) e.symm ∘
      higherRetainedOwnerRename1759 e = id := by
  funext p
  rcases p with ⟨(⟨i,j⟩| (⟨i,j⟩|v)),t⟩
  · change (Sum.inl (e.symm (e i),j),t) = ((Sum.inl (i,j),t) : HigherCellAtom H I J E)
    rw [e.symm_apply_apply]
  · change (Sum.inr (.inl (i,e.symm (e j))),t) = ((Sum.inr (.inl (i,j)),t) : HigherCellAtom H I J E)
    rw [e.symm_apply_apply]
  · rcases v with ⟨⟨i,j⟩,h⟩
    change (Sum.inr (.inr ⟨(e.symm (e i),e.symm (e j)),_⟩),t) =
      ((Sum.inr (.inr ⟨(i,j),h⟩),t) : HigherCellAtom H I J E)
    simp only [e.symm_apply_apply]

/-- Reindex the exact same original marked core. The same evaluation of
the Schubert test and the same scalar fibre are retained; in particular
crossed cells are transported as ordered, distinct pairs. -/
theorem higher_actual_owner_fibre_read1759
    {H H' I J : Type} {E : ℕ}
    (e : H ≃ H')
    (X : H → J → Fin E → ℂ)
    (P : MvPolynomial (HigherCellAtom H I J E) ℂ)
    (R : MvPolynomial (HigherScalarCell1600 H I E) ℂ)
    (hR : R ≠ 0)
    (hFibre : ∀ s, eval s R = eval (fun (q,t) => match q with
      | .inl (i,j) => X i j t
      | .inr v => s (v,t)) P) :
    let P' := rename (higherRetainedOwnerRename1759 e) P
    let R' := rename (higherScalarOwnerRename1759 e) R
    R' ≠ 0 ∧ ∀ s, eval s R' = eval (fun (q,t) => match q with
      | .inl (i,j) => X (e.symm i) j t
      | .inr v => s (v,t)) P' := by
  dsimp only
  refine ⟨fun hz => hR ((rename_injective (R:=ℂ) _ (higherScalarOwnerRename1759 e).injective)
    (hz.trans (map_zero _).symm)),?_⟩
  intro s
  rw [eval_rename,eval_rename,hFibre]
  apply congrArg (fun z => eval z P)
  funext p
  rcases p with ⟨q,t⟩
  rcases q with (⟨i,j⟩|v)
  · change X i j t = X (e.symm (e i)) j t
    rw [e.symm_apply_apply]
  · rfl

#print axioms higherRetainedOwnerRename_symm1759
#print axioms higher_actual_owner_fibre_read1759
end RectangularH3.LowDeficit
