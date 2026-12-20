import FiveCore_diffBpBpPackedBase
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
namespace RectH3.Generated.FiveCore_diffBpBp
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
def row20 (j : Fin 4) : Fin 35 := ⟨20+j.val,by omega⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000
theorem readback20 (i : Fin 4) : pack radix (List.ofFn (fun j => (exactMinor (row20 i) j).val)) = sourcePacked (row20 i) := by
  fin_cases i <;> decide +kernel
#print axioms readback20
theorem bound20 (i : Fin 4) : ∀ j, (if (row20 i)=j then 1 else 0) + 1009 * carry (row20 i) j < radix := by
  fin_cases i <;> decide +kernel
#print axioms bound20
theorem dot20 (i : Fin 4) : (∑ k : Fin 35, (cotangentInv (row20 i) k).val * sourcePacked k) = radix^(row20 i).val + 1009 * pack radix (List.ofFn (carry (row20 i))) := by
  fin_cases i <;> decide +kernel
#print axioms dot20
end RectH3.Generated.FiveCore_diffBpBp
