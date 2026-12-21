import ThirdG8MaskedPivots2342
import ThirdG7ActualBranchLoss2258
import ThirdG7AllBlockRosters2258

namespace RectangularH3.ThirdG9
open Matrix
variable {K I J P : Type*} [Field K] [Fintype I] [Fintype J] [Fintype P] [DecidableEq P] {s : ℕ}

/-- Attach a slot loss to the actual stratum of each original prefix.
Every earlier selection is restricted to the current donor's own block.
This ledger records the actual ranks, not a guessed dimension. -/
def G8GuardedLedger2342 {B : Type*} (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (part : ℕ → B) (sel : ℕ → Prop) (X : Fin s → I → K) (Y : Fin s → J → K)
    (cost : Fin s → ℕ) : Prop := by
  classical
  exact ∀ j : Fin s,
    let take : Fin (j.val+1) → Fin s := Fin.castLE (Nat.succ_le_of_lt j.isLt)
    let keep : Fin (j.val+1) → Prop := fun i => sel i.val ∧ part i.val = part j.val
    ∃ t : G7StepBudgetCode P (EarlierChosen keep (Fin.last j.val)),
      cost j = g7_literal_branch_loss t ∧
      G7OriginalStepStratum M row col (X ∘ take) (Y ∘ take) keep t ∧
      G8OldPivotGuard M row col (X ∘ take) (Y ∘ take) keep t

def G8GuardedLastStep2342 {B : Type*} (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (part : ℕ → B) (sel : ℕ → Prop) (X : Fin (s+1) → I → K) (Y : Fin (s+1) → J → K)
    (last : ℕ) : Prop := by
  classical
  let keep : Fin (s+1) → Prop := fun i => sel i.val ∧ part i.val = part s
  exact ∃ t : G7StepBudgetCode P (EarlierChosen keep (Fin.last s)),
    last = g7_literal_branch_loss t ∧ G7OriginalStepStratum M row col X Y keep t ∧
      G8OldPivotGuard M row col X Y keep t

/-- The last original physical donor extends the published ledger. No
prior label changes its coordinate, rank stratum, or cost. -/
theorem g8_guarded_ledger_extend2342 {B : Type*} (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (part : ℕ → B) (sel : ℕ → Prop) (X : Fin (s+1) → I → K) (Y : Fin (s+1) → J → K)
    (cost : Fin s → ℕ) (last : ℕ)
    (hPrev : G8GuardedLedger2342 M row col part sel (X ∘ Fin.castSucc) (Y ∘ Fin.castSucc) cost)
    (hLast : G8GuardedLastStep2342 M row col part sel X Y last) :
    G8GuardedLedger2342 M row col part sel X Y (Fin.lastCases last cost) := by
  classical
  intro j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i,rfl⟩ | rfl
  · obtain ⟨t,ht,hActual⟩ := hPrev i
    refine ⟨t,(Fin.lastCases_castSucc i).trans ht,?_⟩
    exact hActual
  · obtain ⟨t,ht,hActual⟩ := hLast
    refine ⟨t,Fin.lastCases_last.trans ht,?_⟩
    exact hActual

#print axioms g8_guarded_ledger_extend2342
end RectangularH3.ThirdG9
