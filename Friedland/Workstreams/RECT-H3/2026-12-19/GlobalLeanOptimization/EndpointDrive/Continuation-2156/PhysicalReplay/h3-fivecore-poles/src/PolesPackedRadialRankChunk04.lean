import PolesPackedRadialRankBase
import Lean.Elab.Tactic.Omega
namespace RectH3.Generated.Poles_Reserve
open Matrix RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 25000000
def radialRow04 (i : Fin 4) : Fin 30 := ⟨4+i.val,by omega⟩
theorem radialCheck0_04 (i : Fin 4) : pack radix (List.ofFn (fun j => (radialExactMinor (radialRow04 i) j).val)) = radialPack (radialRow04 i) := by
  fin_cases i <;> decide +kernel
#print axioms radialCheck0_04
theorem radialCheck1_04 (i : Fin 4) : ∀ j : Fin 30, (if (radialRow04 i)=j then 1 else 0) + 1009 * radialCarry (radialRow04 i) j < radix := by
  fin_cases i <;> decide +kernel
#print axioms radialCheck1_04
theorem radialCheck2_04 (i : Fin 4) : (∑ k : Fin 30, (radialRankInv (radialRow04 i) k).val * radialPack k) = radix^((radialRow04 i)).val + 1009 * pack radix (List.ofFn (radialCarry (radialRow04 i))) := by
  fin_cases i <;> decide +kernel
#print axioms radialCheck2_04
end RectH3.Generated.Poles_Reserve
