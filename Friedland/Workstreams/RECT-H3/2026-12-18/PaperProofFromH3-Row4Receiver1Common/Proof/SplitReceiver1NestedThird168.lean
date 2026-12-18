import SplitReceiver1Nested167
import SplitReceiver1ActualThird168

namespace RectangularH3.SmallWide.Split168
open RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split163
open RectangularH3.SmallWide.Split167
open Matrix MvPolynomial
noncomputable section

/-- The evaluation mark is the same physical donor label used in the
literal matrix; pure-unit and combination columns both use this mark. -/
def r1NestedEval : Tag → Fin 593
  | .inl t => (reg14 t).own ⟨14+t.val,by have := t.isLt; omega⟩
  | .inr (.inl _) => exc14.own 23
  | .inr (.inr t) => (reg13 t).own ⟨21+t.val,by have := t.isLt; omega⟩

theorem r1_eval14_raw (t : Fin 6) : (r1NestedEval (.inl t)).val=567+t.val := by
  change 553+(14+t.val)=567+t.val
  omega

theorem r1_eval14exc_raw : (r1NestedEval (.inr (.inl ()))).val=576 := rfl

theorem r1_eval13_raw (t : Fin 4) : (r1NestedEval (.inr (.inr t))).val=534+t.val := by
  change 513+(21+t.val)=534+t.val
  omega

/-- Receipt ordering follows the existing nested literal matrices,
using their exact three axis equivalences. -/
def r1NestedThird : Tag → Fin 26 → Fin 593
  | .inl t => fun j =>
    Sum.elim (fun _ => r1NestedEval (.inl t)) (reg14 t).completion ((axes14 t).symm j)
  | .inr (.inl _) => fun j =>
    Sum.elim (fun _ => r1NestedEval (.inr (.inl ()))) exc14.completion (axes14Exc.symm j)
  | .inr (.inr t) => fun j =>
    Sum.elim (fun _ => r1NestedEval (.inr (.inr t))) (reg13 t).completion ((axes13 t).symm j)

theorem nested_third_14_columns (t : Fin 6) (j : Index (t.val+1) (13-t.val) 12) :
    r1NestedThird (.inl t) (axes14 t j)=
      Sum.elim (fun _ => r1NestedEval (.inl t)) (reg14 t).completion j := by
  simp only [r1NestedThird,Equiv.symm_apply_apply]

theorem nested_third_14exc_columns (j : Index 7 4 15) :
    r1NestedThird (.inr (.inl ())) (axes14Exc j)=
      Sum.elim (fun _ => r1NestedEval (.inr (.inl ()))) exc14.completion j := by
  simp only [r1NestedThird,Equiv.symm_apply_apply]

theorem nested_third_13_columns (t : Fin 4) (j : Index (t.val+1) (8-t.val) 17) :
    r1NestedThird (.inr (.inr t)) (axes13 t j)=
      Sum.elim (fun _ => r1NestedEval (.inr (.inr t))) (reg13 t).completion j := by
  simp only [r1NestedThird,Equiv.symm_apply_apply]

private theorem r1_check14 (t : Fin 6) :
    rawAssignmentOK 1 (actualSlot (.inl t)).val (r1NestedEval (.inl t)).val=true ∧
    ∀ j : Fin 12, rawAssignmentOK 1 (actualSlot (.inl t)).val ((reg14 t).completion j).val=true := by
  fin_cases t <;> decide +kernel

private theorem r1_check14exc :
    rawAssignmentOK 1 (actualSlot (.inr (.inl ()))).val (r1NestedEval (.inr (.inl ()))).val=true ∧
    ∀ j : Fin 15, rawAssignmentOK 1 (actualSlot (.inr (.inl ()))).val (exc14.completion j).val=true := by
  decide +kernel

private theorem r1_check13 (t : Fin 4) :
    rawAssignmentOK 1 (actualSlot (.inr (.inr t))).val (r1NestedEval (.inr (.inr t))).val=true ∧
    ∀ j : Fin 17, rawAssignmentOK 1 (actualSlot (.inr (.inr t))).val ((reg13 t).completion j).val=true := by
  fin_cases t <;> decide +kernel

private theorem r1_nested_raw_check (t : Tag) (j : Fin 26) :
    rawAssignmentOK 1 (actualSlot t).val (r1NestedThird t j).val=true := by
  rcases t with t|_|t
  · have h := r1_check14 t
    have hj := nested_third_14_columns t ((axes14 t).symm j)
    rw [(axes14 t).apply_symm_apply j] at hj
    rw [hj]
    cases (axes14 t).symm j with
    | inl _ => exact h.1
    | inr k => exact h.2 k
  · have h := r1_check14exc
    have hj := nested_third_14exc_columns (axes14Exc.symm j)
    rw [axes14Exc.apply_symm_apply j] at hj
    rw [hj]
    cases axes14Exc.symm j with
    | inl _ => exact h.1
    | inr k => exact h.2 k
  · have h := r1_check13 t
    have hj := nested_third_13_columns t ((axes13 t).symm j)
    rw [(axes13 t).apply_symm_apply j] at hj
    rw [hj]
    cases (axes13 t).symm j with
    | inl _ => exact h.1
    | inr k => exact h.2 k

theorem r1_nested_third_facts (t : Tag) (j : Fin 26) :
    outsideNumber 1 (r1NestedThird t j).val ∧
      thirdAssigned 1 (r1NestedThird t j)=actualSlot t := by
  have h := r1_nested_raw_check t j
  simp only [rawAssignmentOK,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq_true_eq] at h
  exact ⟨h.1,Fin.ext h.2⟩

/-- All receiver-1 nested columns use the exact assigned mark on any
common full third chart. This includes the exceptional tag without
introducing an additional normalization or a different local chart. -/
theorem r1_nested_third_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 1,vecMul (z t.val) G=axis (thirdAssigned 1 t.val))
    (t : Tag) (j : Fin 26) : vecMul (z (r1NestedThird t j)) G=axis (actualSlot t) := by
  let e : Exterior roster next 1 :=
    ⟨r1NestedThird t j,outside_of_raw (r1_nested_third_facts t j).1⟩
  exact (hfull e).trans (congrArg axis (r1_nested_third_facts t j).2)

/-- Both ticket families coexist on precisely the same full receiver-1
third data and fixed pivot. No middle rank has been used here. -/
theorem r1_full_third_with_units_and_nested (E : Fin 79 ⊕ Fin 39 ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      let G := (polyHead E (markRows (segmentedHead 1))).map (eval p)
      (pivotBlock E ((markRows (b:=118) (segmentedHead 1)).map (eval p))).det=1 ∧
      (∀ t : Exterior roster next 1,
        vecMul (fun j => p (t.val,j)) G=axis (thirdAssigned 1 t.val)) ∧
      (∀ (s : Fin 28) (j : Fin 26),
        vecMul (fun l => p (unit1Third s j,l)) G=axis (r1Slots s)) ∧
      ∀ (t : Tag) (j : Fin 26),
        vecMul (fun l => p (r1NestedThird t j,l)) G=axis (actualSlot t) := by
  obtain ⟨p,hp,hfull,hunit⟩ := r1_full_third_with_units E
  let z : ListOf 593 118 := fun i j => p (i,j)
  let G := (polyHead E (markRows (segmentedHead 1))).map (eval p)
  exact ⟨p,hp,hfull,hunit,r1_nested_third_of_full z G hfull⟩

#print axioms r1_nested_third_facts
#print axioms r1_nested_third_of_full
#print axioms r1_full_third_with_units_and_nested
end
end RectangularH3.SmallWide.Split168

