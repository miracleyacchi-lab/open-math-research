import G29DirectTile0A0B46M8N46Numeric
import G29OrdinaryNatFactors
import G29OrdinaryFastPoints
import G29PivotFixtures
import Mathlib.Tactic.FinCases
namespace RectangularH3.External.G29.Direct0A0B46M8N46
noncomputable section
open scoped BigOperators
open RectangularH3.Packet.G29Packed
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 12000
 
theorem pointReceipt : ∀ i,
    fastPointPair01 0 (pivotRowPerm01 0 (ri i)).val = pair i := by decide +kernel
theorem xReceipt : ∀ i, (crossXNat01 0 (pair i).1)[1]! = sx i := by decide +kernel
private theorem yValueReceipt (i : Fin 8) : ∀ j : Fin 46,
    normalizedNat01 0 (pair i).2 25 (25+(0+j.val)+1) 337 = sy i j := by
  fin_cases i <;> decide +kernel
theorem yReceipt (i : Fin 8) (j : Fin 46) :
    (crossYNat01 0 (pair i).2)[0+j.val]! = sy i j := by
  let t : Fin 46 := ⟨0+j.val, by omega⟩
  exact (crossYNat01_get 0 (pair i).2 t).trans (yValueReceipt i j)
theorem lowerSupport (i : Fin 8) :
    ltape i < 2^(10*((ri i).val+1)) ∧ digit (ltape i) (ri i).val = 1 := by
  have h : ∀ i : Fin 8, ltape i < 2^(10*((ri i).val+1)) ∧ digit (ltape i) (ri i).val = 1 :=
    by decide +kernel
  exact h i
theorem upperSupport (j : Fin 46) :
    utape j < 2^(10*((cj j).val+1)) ∧ digit (utape j) (cj j).val = pivotDiag01 0 (cj j) := by
  have h : ∀ j : Fin 46, utape j < 2^(10*((cj j).val+1)) ∧
      digit (utape j) (cj j).val = pivotDiag01 0 (cj j) := by decide +kernel
  exact h j
#print axioms pointReceipt
#print axioms yReceipt
#print axioms lowerSupport
#print axioms upperSupport
end
end RectangularH3.External.G29.Direct0A0B46M8N46
