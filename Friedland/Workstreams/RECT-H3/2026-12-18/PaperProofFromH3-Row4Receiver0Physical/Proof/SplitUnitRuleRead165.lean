import SplitUnitCheck0165
import SplitUnitCheck1165
import SplitUnitCheck2165
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split165
open RectangularH3.SmallWide.Split162.Pilot

theorem unitAll (s : Fin 30) : (receiptThird s).length=27 ∧
    ((unitLabels s).zip (receiptThird s)).all (fun v => decide (unitRule v.1 v.2))=true := by
  fin_cases s
  · exact seatRule0
  · exact seatRule1
  · exact seatRule2
  · exact seatRule3
  · exact seatRule4
  · exact seatRule5
  · exact seatRule6
  · exact seatRule7
  · exact seatRule8
  · exact seatRule9
  · exact seatRule10
  · exact seatRule11
  · exact seatRule12
  · exact seatRule13
  · exact seatRule14
  · exact seatRule15
  · exact seatRule16
  · exact seatRule17
  · exact seatRule18
  · exact seatRule19
  · exact seatRule20
  · exact seatRule21
  · exact seatRule22
  · exact seatRule23
  · exact seatRule24
  · exact seatRule25
  · exact seatRule26
  · exact seatRule27
  · exact seatRule28
  · exact seatRule29

def receiptThirdAt (s : Fin 30) (j : Fin 27) : ℕ :=
  (receiptThird s)[j.val]'(by rw [(unitAll s).1]; exact j.isLt)

theorem all_810_unit_rules (s : Fin 30) (j : Fin 27) :
    unitRule (unitMarks s j).val (receiptThirdAt s j) := by
  have h : j.val<((unitLabels s).zip (receiptThird s)).length := by
    rw [List.length_zip,(unitLabels_good s).2.1,(unitAll s).1,min_self]
    exact j.isLt
  have hm := List.all_eq_true.mp (unitAll s).2 _ (List.getElem_mem h)
  rw [List.getElem_zip] at hm
  exact of_decide_eq_true hm

#print axioms all_810_unit_rules
end RectangularH3.SmallWide.Split165
