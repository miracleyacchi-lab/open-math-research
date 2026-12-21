import HigherActualZeroScalarRecordLight1828

namespace RectangularH3.LowDeficit
open Module

/-- The actual scalar basis index order expected by the joined kernel:
marks, remaining base cells, then ordinary spare cells. -/
def higherT0ScalarLabels {p k : ℕ} {S : Type*} (m : Fin k ↪ Fin (p+1)) :
    (Fin k ⊕ ((Fin p × Fin k) ⊕ (S × Fin k))) ≃ ((Fin (p+1) ⊕ S) × Fin k) where
  toFun := Sum.elim (fun y => (.inl (m y),y))
    (Sum.elim (fun (r,y) => (.inl ((m y).succAbove r),y))
      (fun (s,y) => (.inr s,y)))
  invFun p := match p with
    | (.inl i,y) => match finSuccEquiv' (m y) i with
      | none => .inl y
      | some r => .inr (.inl (r,y))
    | (.inr s,y) => .inr (.inr (s,y))
  left_inv := by
    rintro (y | (⟨r,y⟩ | ⟨s,y⟩))
    · simp
    · simp
    · rfl
  right_inv := by
    rintro ⟨i | s,y⟩
    · refine Fin.succAboveCases (m y) ?_ (fun r => ?_) i
      · simp
      · simp
    · rfl

#print axioms higherT0ScalarLabels
end RectangularH3.LowDeficit
