import PairedOrdinaryMiddle0187
import PairedOrdinaryRaw187

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split168
open RectangularH3.SmallWide.Split171
noncomputable section

set_option maxHeartbeats 1200000 in
private theorem middle0_unit_receipt (i : Fin 32) :
    rawReceipt0 (midUnitSlots0 i)=(unit0MiddleLabels i).map some := by
  fin_cases i <;> decide +kernel

/-- Exact label linkage: compare compact lists once per seat.
No per-column numeric matrix or duplicate raw recognition is verified. -/
theorem middle0_unit_raw (i : Fin 32) (j : Fin 28) :
    rawMiddle0 (midUnitSlots0 i) j=some (midUnit0.labels i j) := by
  have hjL : j.val<(unit0MiddleLabels i).length :=
    Nat.lt_of_lt_of_eq j.isLt (unit0OK i).length_eq.symm
  have hjR : j.val<(rawReceipt0 (midUnitSlots0 i)).length :=
    Nat.lt_of_lt_of_eq j.isLt (rawCheck0 (midUnitSlots0 i)).1.symm
  have h := congrArg (fun l : List (Option ℕ) => l[j.val]?) (middle0_unit_receipt i)
  simp only [List.getElem?_map,List.getElem?_eq_getElem hjR,
    List.getElem?_eq_getElem hjL,Option.map_some] at h
  have he : rawEntry0 (midUnitSlots0 i) j=some (unit0MiddleLabels i)[j.val] :=
    Option.some.inj h
  unfold rawMiddle0
  rw [he]
  apply congrArg some
  apply Fin.ext
  exact Nat.mod_eq_of_lt (unitList_get (unit0OK i) j).1

#print axioms middle0_unit_raw
end
end RectangularH3.SmallWide.Paired186.Ordinary
