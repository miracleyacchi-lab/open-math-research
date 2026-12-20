import FiveCore_diffBpBpPackedBase
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
namespace RectH3.Generated.FiveCore_diffBpBp
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
def row00 (j : Fin 4) : Fin 35 := ⟨0+j.val,by omega⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
theorem readback00 (i : Fin 4) : pack radix (List.ofFn (fun j => (exactMinor (row00 i) j).val)) = sourcePacked (row00 i) := by
  fin_cases i <;> decide +kernel
#print axioms readback00
theorem bound00 (i : Fin 4) : ∀ j, (if (row00 i)=j then 1 else 0) + 1009 * carry (row00 i) j < radix := by
  fin_cases i <;> decide +kernel
#print axioms bound00
theorem dot00 (i : Fin 4) : (∑ k : Fin 35, (cotangentInv (row00 i) k).val * sourcePacked k) = radix^(row00 i).val + 1009 * pack radix (List.ofFn (carry (row00 i))) := by
  fin_cases i <;> decide +kernel
#print axioms dot00
end RectH3.Generated.FiveCore_diffBpBp
