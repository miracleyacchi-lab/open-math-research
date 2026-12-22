import HigherActualAllSpareCore1522Relink1328

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- A literal bijection back to the original base and spare labels. Its two
equations are those used by the t=0 scalar roster, not a fresh indexing
of the available reserve rows. -/
theorem higher_actual_spare_labels1522
    (I : Type*) (n : ℕ) :
    ∃ e : I ⊕ Fin n ≃ actualSpareRows I n,
      (∀ i, e (.inl i) = actualSpareKeep n i) ∧
      (∀ i, e (.inr i) = actualSpareLabel n i) := by
  induction n with
  | zero =>
    let e : I ⊕ Fin 0 ≃ actualSpareRows I 0 :=
      { toFun := Sum.elim id Fin.elim0
        invFun := Sum.inl
        left_inv := by rintro (i|i); exacts [rfl,i.elim0]
        right_inv := fun _ => rfl }
    exact ⟨e,fun _ => rfl,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨e,hl,hr⟩ := ih
    let step : I ⊕ Fin (n+1) ≃ (I ⊕ Fin n) ⊕ Unit :=
      { toFun := Sum.elim (fun i => .inl (.inl i))
          (fun i => Fin.lastCases (.inr ()) (fun j => .inl (.inr j)) i)
        invFun := Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Fin.castSucc))
          (fun _ => .inr (Fin.last n))
        left_inv := by
          rintro (i|i)
          · rfl
          · induction i using Fin.lastCases with
            | last => simp
            | cast j => simp
        right_inv := by
          rintro ((i|i)|⟨⟩)
          · rfl
          · simp
          · simp }
    refine ⟨step.trans (Equiv.sumCongr e (Equiv.refl Unit)),fun i => ?_,fun i => ?_⟩
    · exact congrArg Sum.inl (hl i)
    · induction i using Fin.lastCases with
      | last =>
        rw [actualSpareLabel_last]
        change (Equiv.sumCongr e (Equiv.refl Unit))
          (Fin.lastCases (Sum.inr ()) (fun j => Sum.inl (Sum.inr j)) (Fin.last n)) = _
        rw [Fin.lastCases_last]
        rfl
      | cast j =>
        rw [actualSpareLabel_castSucc]
        change (Equiv.sumCongr e (Equiv.refl Unit))
          (Fin.lastCases (Sum.inr ()) (fun j => Sum.inl (Sum.inr j)) j.castSucc) = _
        rw [Fin.lastCases_castSucc]
        exact congrArg Sum.inl (hr j)

#print axioms higher_actual_spare_labels1522
end RectangularH3.LowDeficit
