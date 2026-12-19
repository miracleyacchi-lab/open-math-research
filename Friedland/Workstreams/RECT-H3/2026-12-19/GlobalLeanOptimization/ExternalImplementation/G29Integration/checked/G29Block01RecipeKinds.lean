import G29Block01DataAudit

namespace RectangularH3.External.G29
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Third-coordinate support in physical-index order, not in the pivot order. -/
def physicalKind01 (i : Nat) : List Nat :=
  if i < 608 then [0] else
  if i < 1216 then [1] else
  if i < 1218 then [0,1] else
  if i < 1712 then [0] else
  if i < 2208 then [1] else [0]

private theorem physicalKind01_list :
    reducedPointRecipe01.map (fun r => r.2.2) = (List.range 2210).map physicalKind01 := by
  decide +kernel

theorem physicalKind01_at (i : Fin 2210) :
    (reducedPointRecipe01[i.val]'(by simpa only [reducedPointRecipe01_size] using i.isLt)).2.2 =
      physicalKind01 i.val := by
  have hi : i.val < reducedPointRecipe01.length := by simpa only [reducedPointRecipe01_size] using i.isLt
  have hj : i.val < (List.range 2210).length := by simpa only [List.length_range] using i.isLt
  have h := congrArg (fun l : List (List Nat) => l[i.val]?) physicalKind01_list
  simpa only [List.getElem?_map, getElem?_pos reducedPointRecipe01 i.val hi, getElem?_pos (List.range 2210) i.val hj,
    Option.map_some, List.getElem_range, Option.some.injEq] using h

theorem selected_point_kind01 (j : Fin 2208) :
    (selectedPoint01 j).2.2 = physicalKind01 (selectedCol01 j).val :=
  physicalKind01_at (selectedCol01 j)

#print axioms selected_point_kind01
end RectangularH3.External.G29
