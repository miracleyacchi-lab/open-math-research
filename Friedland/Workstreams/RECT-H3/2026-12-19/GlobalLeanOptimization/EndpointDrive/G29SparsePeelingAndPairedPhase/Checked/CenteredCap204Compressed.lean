import CenteredCap204BenchBase
namespace RectangularH3.Centered.FloorRoster.NewBand26_103_204
open Histogram Packet
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

local instance prodKeyDecEq {α β : Type} [DecidableEq α] [DecidableEq β] :
    DecidableEq (α × β) := fun x y =>
  decidable_of_iff (x.1 = y.1 ∧ x.2 = y.2)
    ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

def representative (i : Fin 2) : Fin 26 := Fin.castLE (by decide) i
def chooseRep (i : Fin 26) : Fin 2 := ⟨i.val % 2, by omega⟩
theorem compressed_key204 : ∀ g : Fin 26, rowKey g = rowKey (representative (chooseRep g)) := by
  decide +kernel
theorem rep_cap204 : ∀ g : Fin 2, capAt (representative g) = true := by decide +kernel
theorem compressed_cap204 (g : Fin 26) : capAt g = true :=
  (cap_of_key _ _ (compressed_key204 g)).trans (rep_cap204 (chooseRep g))
#print axioms compressed_cap204
end RectangularH3.Centered.FloorRoster.NewBand26_103_204
