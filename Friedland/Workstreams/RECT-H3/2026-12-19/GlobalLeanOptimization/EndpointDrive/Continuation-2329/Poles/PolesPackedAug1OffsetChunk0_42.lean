import PolesPackedAug1OffsetBase
import Lean.Elab.Tactic.Omega
namespace RectH3.Generated.Poles_Reserve
open scoped BigOperators
open RectangularH3.FiveCorePoles RectangularH3.Packet.G29Packed
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 512

def aug1LeftBoundsAt42Index (i : Fin 1) : Fin 43 := ⟨42+i.val, by omega⟩
theorem aug1LeftBoundsAt42 (i : Fin 1) : ∀ j : Fin 48, 0 ≤ aug1A (aug1LeftBoundsAt42Index i) j ∧ aug1Left (aug1LeftBoundsAt42Index i) j ≤ 2^20 := by
  fin_cases i
  decide +kernel
#print axioms aug1LeftBoundsAt42
end RectH3.Generated.Poles_Reserve
