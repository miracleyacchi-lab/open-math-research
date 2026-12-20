import FiveCore_diffBpBpPackedBase
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
namespace RectH3.Generated.FiveCore_diffBpBp
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
def row04 (j : Fin 4) : Fin 35 := ⟨4+j.val,by omega⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
theorem readback04 (i : Fin 4) : pack radix (List.ofFn (fun j => (exactMinor (row04 i) j).val)) = sourcePacked (row04 i) := by
  fin_cases i <;> decide +kernel
#print axioms readback04
theorem bound04 (i : Fin 4) : ∀ j, (if (row04 i)=j then 1 else 0) + 1009 * carry (row04 i) j < radix := by
  fin_cases i <;> decide +kernel
#print axioms bound04
theorem dot04 (i : Fin 4) : (∑ k : Fin 35, (cotangentInv (row04 i) k).val * sourcePacked k) = radix^(row04 i).val + 1009 * pack radix (List.ofFn (carry (row04 i))) := by
  fin_cases i <;> decide +kernel
#print axioms dot04
end RectH3.Generated.FiveCore_diffBpBp
