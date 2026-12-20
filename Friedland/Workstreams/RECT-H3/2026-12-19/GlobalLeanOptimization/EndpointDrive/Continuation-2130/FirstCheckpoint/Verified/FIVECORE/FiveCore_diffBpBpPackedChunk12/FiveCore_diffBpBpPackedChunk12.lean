import FiveCore_diffBpBpPackedBase
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
namespace RectH3.Generated.FiveCore_diffBpBp
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
def row12 (j : Fin 4) : Fin 35 := ⟨12+j.val,by omega⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
theorem readback12 (i : Fin 4) : pack radix (List.ofFn (fun j => (exactMinor (row12 i) j).val)) = sourcePacked (row12 i) := by
  fin_cases i <;> decide +kernel
#print axioms readback12
theorem bound12 (i : Fin 4) : ∀ j, (if (row12 i)=j then 1 else 0) + 1009 * carry (row12 i) j < radix := by
  fin_cases i <;> decide +kernel
#print axioms bound12
theorem dot12 (i : Fin 4) : (∑ k : Fin 35, (cotangentInv (row12 i) k).val * sourcePacked k) = radix^(row12 i).val + 1009 * pack radix (List.ofFn (carry (row12 i))) := by
  fin_cases i <;> decide +kernel
#print axioms dot12
end RectH3.Generated.FiveCore_diffBpBp
