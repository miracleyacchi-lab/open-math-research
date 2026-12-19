import G29Block01BankSelection

namespace RectangularH3.External.G29
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/-- Original physical indices, monotonically listed within each bank.
This is the order used when evaluating the rectangular PLU factorization. -/
def ordinaryPhysicalIndex01 (k : Fin 2) (i : Fin 1103) : Nat :=
  if k.val = 0 then
    if i.val < 607 then i.val + 1 else
    if i.val < 1101 then i.val + 611 else i.val + 1107
  else
    if i.val = 0 then 608 else
    if i.val < 607 then i.val + 609 else i.val + 1105

theorem ordinaryPick01_physical (k : Fin 2) (i : Fin 1103) :
    (selectedCol01 (ordinaryPick01 k i)).val = ordinaryPhysicalIndex01 k i := by
  rw [selectedCol01_eq_physicalAt01]
  fin_cases k <;> revert i <;> decide +kernel

#print axioms ordinaryPick01_physical
end RectangularH3.External.G29
