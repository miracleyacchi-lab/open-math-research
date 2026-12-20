import FiveCore_diffBpBpPackedBase
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
namespace RectH3.Generated.FiveCore_diffBpBp
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
def row16 (j : Fin 4) : Fin 35 := ⟨16+j.val,by omega⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
theorem readback16 (i : Fin 4) : pack radix (List.ofFn (fun j => (exactMinor (row16 i) j).val)) = sourcePacked (row16 i) := by
  fin_cases i <;> decide +kernel
#print axioms readback16
theorem bound16 (i : Fin 4) : ∀ j, (if (row16 i)=j then 1 else 0) + 1009 * carry (row16 i) j < radix := by
  fin_cases i <;> decide +kernel
#print axioms bound16
theorem dot16 (i : Fin 4) : (∑ k : Fin 35, (cotangentInv (row16 i) k).val * sourcePacked k) = radix^(row16 i).val + 1009 * pack radix (List.ofFn (carry (row16 i))) := by
  fin_cases i <;> decide +kernel
#print axioms dot16
end RectH3.Generated.FiveCore_diffBpBp
