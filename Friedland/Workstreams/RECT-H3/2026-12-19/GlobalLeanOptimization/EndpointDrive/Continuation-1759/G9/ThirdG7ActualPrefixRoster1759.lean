import ThirdG7ActualTransition1522

namespace RectangularH3.ThirdG9
open Matrix Module
variable {n : ℕ}

abbrev G7BeforeCut (sel : Fin n → Prop) (j : ℕ) :=
  {i : Fin n // i.val < j ∧ sel i}

/-- Exactly the old labels plus the original next selected label, with no
resampling or artificial centre. Used from j=0 through j=n−1. -/
def g7SelectedAppendLabel (sel : Fin n → Prop) (j : Fin n) (hj : sel j) :
    Option (G7BeforeCut sel j.val) ≃ G7BeforeCut sel (j.val+1) where
  toFun o := o.elim ⟨j, Nat.lt_succ_self _, hj⟩
    (fun a => ⟨a.val, Nat.lt_trans a.property.1 (Nat.lt_succ_self _), a.property.2⟩)
  invFun b :=
    if h : b.val.val < j.val then some ⟨b.val,h,b.property.2⟩ else none
  left_inv o := by
    cases o with
    | none => simp [Option.elim]
    | some a => simp [Option.elim,a.property.1]
  right_inv b := by
    by_cases hb : b.val.val < j.val
    · simp [hb,Option.elim]
    · simp only [dif_neg hb,Option.elim]
      apply Subtype.ext
      apply Fin.ext
      change j.val = b.val.val
      have h := b.property.1
      omega

theorem g7_selected_append_original_value (sel : Fin n → Prop) (j : Fin n) (hj : sel j)
    (o : Option (G7BeforeCut sel j.val)) :
    (g7SelectedAppendLabel sel j hj o).val = o.elim j (fun a => a.val) := by
  cases o <;> rfl

def g7UnselectedAppendLabel (sel : Fin n → Prop) (j : Fin n) (hj : ¬sel j) :
    G7BeforeCut sel j.val ≃ G7BeforeCut sel (j.val+1) :=
  Equiv.subtypeEquivRight <| fun a => by
    constructor
    · exact fun h => ⟨Nat.lt_trans h.1 (Nat.lt_succ_self _), h.2⟩
    · rintro ⟨ha,hs⟩
      refine ⟨?_,hs⟩
      by_contra! h
      have hz : a.val = j.val := by omega
      exact hj ((Fin.ext hz : a = j) ▸ hs)

theorem g7_unselected_append_original_value (sel : Fin n → Prop) (j : Fin n) (hj : ¬sel j)
    (a : G7BeforeCut sel j.val) :
    (g7UnselectedAppendLabel sel j hj a).val = a.val := rfl

theorem g7_empty_prefix (sel : Fin n → Prop) : IsEmpty (G7BeforeCut sel 0) :=
  ⟨fun i => Nat.not_lt_zero _ i.property.1⟩

def g7_terminal_prefix (sel : Fin n → Prop) :
    G7BeforeCut sel n ≃ {i : Fin n // sel i} :=
  Equiv.subtypeEquivRight (fun i => and_iff_right i.isLt)

/-- A selected step changes the actual centre span by exactly the
one original labelled vector; an unselected step leaves it unchanged. -/
theorem g7_actual_prefix_span_step {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] [Module.Finite K X] (sel : Fin n → Prop) (f : Fin n → X)
    (j : Fin n) :
    let S := Submodule.span K (Set.range fun a : G7BeforeCut sel j.val => f a.val)
    let S' := Submodule.span K (Set.range fun a : G7BeforeCut sel (j.val+1) => f a.val)
    Module.finrank K S' =
      Module.finrank K S + (@ite ℕ (∃ _ : sel j, f j ∉ S) (Classical.propDecidable _) 1 0) := by
  classical
  dsimp only
  by_cases hj : sel j
  · have he : Set.range (fun a : G7BeforeCut sel (j.val+1) => f a.val) =
        insert (f j) (Set.range fun a : G7BeforeCut sel j.val => f a.val) := by
      ext z
      constructor
      · rintro ⟨a,rfl⟩
        obtain ⟨o,rfl⟩ := (g7SelectedAppendLabel sel j hj).surjective a
        change f (g7SelectedAppendLabel sel j hj o).val ∈ _
        rw [g7_selected_append_original_value]
        cases o with
        | none => exact Set.mem_insert _ _
        | some i => exact Set.mem_insert_of_mem _ ⟨i,rfl⟩
      · intro h
        rcases Set.mem_insert_iff.mp h with rfl | ⟨i,rfl⟩
        · exact ⟨g7SelectedAppendLabel sel j hj none,rfl⟩
        · exact ⟨g7SelectedAppendLabel sel j hj (some i),rfl⟩
    rw [he]
    simp only [hj, exists_true_left]
    split_ifs with hf
    · rw [Submodule.span_insert_eq_span hf, Nat.add_zero]
    · rw [Submodule.span_insert, sup_comm, Submodule.finrank_sup_span_singleton hf]
  · have he : Set.range (fun a : G7BeforeCut sel (j.val+1) => f a.val) =
        Set.range (fun a : G7BeforeCut sel j.val => f a.val) := by
      ext z
      constructor
      · rintro ⟨a,rfl⟩
        obtain ⟨b,rfl⟩ := (g7UnselectedAppendLabel sel j hj).surjective a
        exact ⟨b,rfl⟩
      · rintro ⟨a,rfl⟩
        exact ⟨g7UnselectedAppendLabel sel j hj a,rfl⟩
    rw [he]
    simp [hj]

#print axioms g7_actual_prefix_span_step
#print axioms g7_selected_append_original_value
#print axioms g7_unselected_append_original_value
#print axioms g7_terminal_prefix
end RectangularH3.ThirdG9
