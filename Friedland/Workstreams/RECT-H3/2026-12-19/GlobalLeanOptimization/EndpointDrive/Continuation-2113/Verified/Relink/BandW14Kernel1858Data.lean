import BandW14Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW14Norm1858C : Matrix (Fin 24) (Fin 27) (ZMod 1009) := fun i j => (BandW14Norm1858B i j : ZMod 1009)
def BandW14Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW14Norm1858A i j : ZMod 1009)
def BandW14Norm1858Kernel : Matrix (Fin 27) (Fin 3) (ZMod 1009) := fun i j =>
  (((#[0x12a905f8, 0x33be6268, 0x273e99c9, 0x24c48a66, 0xa4d7d5c, 0x2b1a3a2f, 0x265cc8b5, 0x266e2152, 0x1e39dfc9, 0x3d958593, 0x304409f7, 0x38a28a8, 0x1f46939, 0x1ad6e301, 0x78d9964, 0x24be6954, 0x9f5a07c, 0x1c94e81f, 0xf21c6bf, 0x3da1ef9e, 0x32ebd2d4, 0x32088f60, 0x26eb9a14, 0x1bdc24da, 0x1, 0x400, 0x100000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW14Norm1858Ix : Fin 24 ⊕ Fin 3 ≃ Fin 27 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW14Norm1858Pivot : ∀ i j : Fin 24, (BandW14Norm1858R i (BandW14Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW14Norm1858Free : ∀ (i : Fin 24) (j : Fin 3), (BandW14Norm1858R i (BandW14Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW14Norm1858Kernel (BandW14Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW14Norm1858FreeRows : ∀ i j : Fin 3, BandW14Norm1858Kernel (BandW14Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW14Norm1858Pivot
#print axioms BandW14Norm1858Free
#print axioms BandW14Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
