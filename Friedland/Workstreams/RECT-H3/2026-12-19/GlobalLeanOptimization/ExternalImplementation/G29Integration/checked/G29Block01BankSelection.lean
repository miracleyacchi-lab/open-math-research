import G29Block01RecipeKinds
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

namespace RectangularH3.External.G29
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Arithmetic lookup for the fixed selection permutation. -/
def physicalAt01 (i : Nat) : Nat :=
  if i < 607 then i + 1 else
  if i < 708 then i + 609 else
  if i < 709 then i + 610 else
  if i < 710 then i + 608 else
  if i < 1103 then i + 609 else
  if i < 1104 then i + 1105 else
  if i < 1216 then i + 0 else
  if i < 1217 then i - 608 else
  if i < 1315 then i - 607 else
  if i < 1316 then i - 606 else
  if i < 1317 then i - 608 else
  if i < 1710 then i - 607 else
  if i < 2206 then i + 2 else
  if i < 2207 then i - 1103 else
  if i < 2208 then i + 2 else
  0

private theorem select_from_physicalAt01 :
    selectedCols01 = (List.range 2208).map physicalAt01 := by
  decide +kernel

theorem selectedCol01_eq_physicalAt01 (j : Fin 2208) :
    (selectedCol01 j).val = physicalAt01 j.val := by
  have hi : j.val < selectedCols01.length := by simpa only [selectedCols01_size] using j.isLt
  have hj : j.val < (List.range 2208).length := by simpa only [List.length_range] using j.isLt
  have h := congrArg (fun l : List Nat => l[j.val]?) select_from_physicalAt01
  change selectedCols01[j.val]'hi = _
  simpa only [List.getElem?_map, getElem?_pos selectedCols01 j.val hi, getElem?_pos (List.range 2208) j.val hj,
    Option.map_some, List.getElem_range, Option.some.injEq] using h

/-- The fixed PLU's ordinary rows in sorted physical-index order, encoded
    as positions in the existing length-2208 selected list. -/
def ordinaryPick01 (k : Fin 2) (i : Fin 1103) : Fin 2208 :=
  ⟨if k.val = 0 then
      if i.val < 607 then i.val else if i.val < 706 then i.val+2 else
      if i.val = 706 then 709 else if i.val = 707 then 708 else
      if i.val < 1102 then i.val+2 else 2207
    else
      if i.val < 99 then i.val+1216 else if i.val = 99 then 1316 else
      if i.val = 100 then 1315 else if i.val < 494 then i.val+1216 else
      if i.val = 494 then 2206 else if i.val < 607 then i.val+609 else i.val+1103, by
    have h := i.isLt
    split <;> split_ifs <;> omega⟩

theorem ordinaryPick01_kind (k : Fin 2) (i : Fin 1103) :
    (selectedPoint01 (ordinaryPick01 k i)).2.2 = [k.val] := by
  rw [selected_point_kind01, selectedCol01_eq_physicalAt01]
  fin_cases k <;> revert i <;> decide +kernel

#print axioms ordinaryPick01_kind
end RectangularH3.External.G29
