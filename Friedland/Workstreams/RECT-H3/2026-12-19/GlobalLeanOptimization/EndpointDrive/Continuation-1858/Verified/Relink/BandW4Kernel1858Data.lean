import BandW4Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW4Norm1858C : Matrix (Fin 24) (Fin 25) (ZMod 1009) := fun i j => (BandW4Norm1858B i j : ZMod 1009)
def BandW4Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW4Norm1858A i j : ZMod 1009)
def BandW4Norm1858Kernel : Matrix (Fin 25) (Fin 1) (ZMod 1009) := fun i j =>
  (((#[0x2d, 0x200, 0x2ed, 0x1c9, 0x1a4, 0x19b, 0x255, 0x174, 0x3c8, 0x1c7, 0x268, 0x357, 0xc0, 0x76, 0x1be, 0xd8, 0x397, 0x29c, 0x376, 0xf7, 0x1eb, 0x77, 0x3d2, 0x340, 0x1] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW4Norm1858Ix : Fin 24 ⊕ Fin 1 ≃ Fin 25 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW4Norm1858Pivot : ∀ i j : Fin 24, (BandW4Norm1858R i (BandW4Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW4Norm1858Free : ∀ (i : Fin 24) (j : Fin 1), (BandW4Norm1858R i (BandW4Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW4Norm1858Kernel (BandW4Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW4Norm1858FreeRows : ∀ i j : Fin 1, BandW4Norm1858Kernel (BandW4Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW4Norm1858Pivot
#print axioms BandW4Norm1858Free
#print axioms BandW4Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
