import FiveCore_diffBpBpPackedBase
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
namespace RectH3.Generated.FiveCore_diffBpBp
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
def row08 (j : Fin 4) : Fin 35 := ⟨8+j.val,by omega⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
theorem readback08 (i : Fin 4) : pack radix (List.ofFn (fun j => (exactMinor (row08 i) j).val)) = sourcePacked (row08 i) := by
  fin_cases i <;> decide +kernel
#print axioms readback08
theorem bound08 (i : Fin 4) : ∀ j, (if (row08 i)=j then 1 else 0) + 1009 * carry (row08 i) j < radix := by
  fin_cases i <;> decide +kernel
#print axioms bound08
theorem dot08 (i : Fin 4) : (∑ k : Fin 35, (cotangentInv (row08 i) k).val * sourcePacked k) = radix^(row08 i).val + 1009 * pack radix (List.ofFn (carry (row08 i))) := by
  fin_cases i <;> decide +kernel
#print axioms dot08
end RectH3.Generated.FiveCore_diffBpBp
