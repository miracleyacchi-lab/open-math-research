import ThirdG7ActualNextBudget2258

namespace RectangularH3.ThirdG9
open Matrix
variable {K I J P : Type*} [Field K] [Fintype I] [Fintype J]
  [Fintype P] [DecidableEq P] {s : ℕ}

/-- Changing only unselected old factors cannot change the calibrated
physical stratum of this donor step. This is the readback required by a
block-local reset, where the temporary masked raw roster omits outside
labels but does not affect the actual occupied-chart budget. -/
theorem g7_original_step_stratum_same_selected
    (M : Matrix I J K) (row : P ↪ I) (col : P ↪ J)
    (X X' : Fin (s+1) → I → K) (Y Y' : Fin (s+1) → J → K)
    (sel : Fin (s+1) → Prop) [DecidablePred sel]
    (t : G7StepBudgetCode P (EarlierChosen sel (Fin.last s)))
    (hX : ∀ i : EarlierChosen sel (Fin.last s), X' i.val = X i.val)
    (hY : ∀ i : EarlierChosen sel (Fin.last s), Y' i.val = Y i.val)
    (hxx : X' (Fin.last s) = X (Fin.last s))
    (hyy : Y' (Fin.last s) = Y (Fin.last s)) :
    G7OriginalStepStratum M row col X' Y' sel t ↔
      G7OriginalStepStratum M row col X Y sel t := by
  have hL : g7PrefixL M col sel X' (Fin.last s) = g7PrefixL M col sel X (Fin.last s) := by
    ext i j
    exact congrArg (fun x => donorFirstCoords M col x i) (hX j)
  have hR : g7PrefixR M row col sel Y' (Fin.last s) = g7PrefixR M row col sel Y (Fin.last s) := by
    ext i j
    exact congrArg (fun y => donorSecondCoords M row col y j) (hY i)
  dsimp only [G7OriginalStepStratum]
  rw [hL,hR,hxx,hyy]

#print axioms g7_original_step_stratum_same_selected
end RectangularH3.ThirdG9
