import HigherActualOwnerIteration1312Relink1328

namespace RectangularH3.LowDeficit

/-- The marked append rows are exactly first/conserved owners and the
*last* row of each two-edge append. Intermediate rows are not marks. -/
def higherActualOriginalMarks1732 :
    (n : ℕ) → ((Bool ⊕ Unit) ⊕ Fin n) ↪ higherOwnerRows (Bool ⊕ Unit) n
  | 0 => ⟨Sum.elim id Fin.elim0,by
      intro i j h
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl h
        | inr j => exact j.elim0
      | inr i => exact i.elim0⟩
  | n+1 => by
      let f := higherActualOriginalMarks1732 n
      let g : ((Bool ⊕ Unit) ⊕ Fin (n+1)) → higherOwnerRows (Bool ⊕ Unit) (n+1) :=
        Sum.elim (fun a => .inl (.inl (f (.inl a))))
          (fun a => Fin.lastCases (.inr ()) (fun j => .inl (.inl (f (.inr j)))) a)
      refine ⟨g,?_⟩
      have hr (t : Fin n) : g (.inr t.castSucc) = .inl (.inl (f (.inr t))) := by
        change Fin.lastCases (motive := fun _ : Fin (n+1) => (higherOwnerRows (Bool ⊕ Unit) n ⊕ Unit) ⊕ Unit) (.inr ()) (fun j => .inl (.inl (f (.inr j)))) t.castSucc = _
        rw [Fin.lastCases_castSucc]
      have hl (t : Bool ⊕ Unit) : g (.inl t) = .inl (.inl (f (.inl t))) := rfl
      have hlast : g (.inr (Fin.last n)) = .inr () := by
        change Fin.lastCases (motive := fun _ : Fin (n+1) => (higherOwnerRows (Bool ⊕ Unit) n ⊕ Unit) ⊕ Unit) (.inr ()) (fun j => .inl (.inl (f (.inr j)))) (Fin.last n) = _
        rw [Fin.lastCases_last]
      intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          rw [hl,hl] at h
          exact congrArg Sum.inl (Sum.inl.inj (f.injective (Sum.inl.inj (Sum.inl.inj h))))
        | inr b =>
          revert h
          refine Fin.lastCases ?_ (fun j => ?_) b
          · intro h
            rw [hl,hlast] at h
            cases h
          · intro h
            rw [hl,hr] at h
            have he := f.injective (Sum.inl.inj (Sum.inl.inj h))
            cases he
      | inr a =>
        cases b with
        | inl b =>
          revert h
          refine Fin.lastCases ?_ (fun j => ?_) a
          · intro h
            rw [hlast,hl] at h
            cases h
          · intro h
            rw [hr,hl] at h
            have he := f.injective (Sum.inl.inj (Sum.inl.inj h))
            cases he
        | inr b =>
          revert h
          refine Fin.lastCases ?_ (fun i => ?_) a
          · refine Fin.lastCases (fun _ => rfl) (fun j => ?_) b
            intro h
            rw [hlast,hr] at h
            cases h
          · refine Fin.lastCases ?_ (fun j => ?_) b
            · intro h
              rw [hr,hlast] at h
              cases h
            · intro h
              rw [hr,hr] at h
              have he := f.injective (Sum.inl.inj (Sum.inl.inj h))
              exact congrArg (fun t : Fin n => Sum.inr t.castSucc) (Sum.inr.inj he)

/-- Reading those labels in the original append table returns the
literal first three maps and the full two-update endpoint at each later
owner, with no use of the intermediate map. -/
theorem higher_actual_original_marks_read1732
    {Y W : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    (F : Bool ⊕ Unit → Y →ₗ[ℂ] W) (A B : ℕ → Module.End ℂ Y) (n : ℕ) :
    (∀ i, higherOwnerTable F (.inr ()) (.inl false) (.inl true) A B n
      (higherActualOriginalMarks1732 n (.inl i)) = F i) ∧
    ∀ i : Fin n, higherOwnerTable F (.inr ()) (.inl false) (.inl true) A B n
      (higherActualOriginalMarks1732 n (.inr i)) =
        F (.inr ()) + (F (.inl false)).comp (A i.val) + (F (.inl true)).comp (B i.val) := by
  induction n with
  | zero =>
    refine ⟨fun i => rfl,fun i => i.elim0⟩
  | succ n ih =>
    refine ⟨?_,?_⟩
    · intro i
      exact ih.1 i
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hlast : higherActualOriginalMarks1732 (n+1) (.inr (Fin.last n)) = .inr () := by
          change Fin.lastCases (motive := fun _ : Fin (n+1) => (higherOwnerRows (Bool ⊕ Unit) n ⊕ Unit) ⊕ Unit) (.inr ())
            (fun j => .inl (.inl (higherActualOriginalMarks1732 n (.inr j)))) (Fin.last n) = _
          rw [Fin.lastCases_last]
        rw [hlast]
        rfl
      · have hstep : higherActualOriginalMarks1732 (n+1) (.inr j.castSucc) =
            .inl (.inl (higherActualOriginalMarks1732 n (.inr j))) := by
          change Fin.lastCases (motive := fun _ : Fin (n+1) =>
            (higherOwnerRows (Bool ⊕ Unit) n ⊕ Unit) ⊕ Unit) (.inr ())
            (fun i => .inl (.inl (higherActualOriginalMarks1732 n (.inr i)))) j.castSucc = _
          rw [Fin.lastCases_castSucc]
        rw [hstep]
        exact ih.2 j

theorem higher_owner_rows_card1732 (n : ℕ) :
    Fintype.card (higherOwnerRows (Bool ⊕ Unit) n) = 3+2*n := by
  induction n with
  | zero => simp [higherOwnerRows]
  | succ n ih =>
    change Fintype.card ((higherOwnerRows (Bool ⊕ Unit) n ⊕ Unit) ⊕ Unit) = _
    simp only [Fintype.card_sum,Fintype.card_unit,ih]
    omega

#print axioms higherActualOriginalMarks1732
#print axioms higher_actual_original_marks_read1732
#print axioms higher_owner_rows_card1732
end RectangularH3.LowDeficit
