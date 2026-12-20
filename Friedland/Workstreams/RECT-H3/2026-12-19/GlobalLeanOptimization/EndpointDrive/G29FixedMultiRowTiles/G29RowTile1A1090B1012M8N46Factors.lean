import G29RowTile1A1090B1012M8N46Numeric
import G29OrdinaryNatFactors
import Mathlib.Tactic.FinCases
namespace RectangularH3.External.G29.Multi1A1090B1012M8N46
noncomputable section
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000

theorem xReceipt : ∀ i, (crossXNat01 1 (pair i).1)[22]! = sx i := by decide +kernel
private theorem yValueReceipt (i : Fin 8) : ∀ j : Fin 46,
    normalizedNat01 1 (pair i).2 25 (25+j.val+1) 838 = sy i j := by
  fin_cases i <;> decide +kernel
theorem yReceipt (i : Fin 8) (j : Fin 46) :
    (crossYNat01 1 (pair i).2)[0+j.val]! = sy i j := by
  simpa only [zero_add] using
    (crossYNat01_get 1 (pair i).2 j).trans (yValueReceipt i j)
#print axioms xReceipt
#print axioms yReceipt
end
end RectangularH3.External.G29.Multi1A1090B1012M8N46
