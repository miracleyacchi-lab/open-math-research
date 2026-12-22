import BandW37Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW37Norm1858C : Matrix (Fin 24) (Fin 25) (ZMod 1009) := fun i j => (BandW37Norm1858B i j : ZMod 1009)
def BandW37Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW37Norm1858A i j : ZMod 1009)
def BandW37Norm1858Kernel : Matrix (Fin 25) (Fin 1) (ZMod 1009) := fun i j =>
  (((#[0x276, 0x169, 0x2c9, 0x110, 0xaf, 0x142, 0x316, 0x219, 0x251, 0x3e3, 0x6, 0x29, 0x128, 0x5f, 0x16b, 0x1f1, 0x270, 0x1b, 0x337, 0x1ee, 0x20a, 0x3d6, 0x139, 0x2cf, 0x1] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW37Norm1858Ix : Fin 24 ⊕ Fin 1 ≃ Fin 25 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW37Norm1858Pivot : ∀ i j : Fin 24, (BandW37Norm1858R i (BandW37Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW37Norm1858Free : ∀ (i : Fin 24) (j : Fin 1), (BandW37Norm1858R i (BandW37Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW37Norm1858Kernel (BandW37Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW37Norm1858FreeRows : ∀ i j : Fin 1, BandW37Norm1858Kernel (BandW37Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW37Norm1858Pivot
#print axioms BandW37Norm1858Free
#print axioms BandW37Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
