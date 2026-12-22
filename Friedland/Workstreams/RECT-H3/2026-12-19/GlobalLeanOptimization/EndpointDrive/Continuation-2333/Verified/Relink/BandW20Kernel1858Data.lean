import BandW20Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW20Norm1858C : Matrix (Fin 24) (Fin 26) (ZMod 1009) := fun i j => (BandW20Norm1858B i j : ZMod 1009)
def BandW20Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW20Norm1858A i j : ZMod 1009)
def BandW20Norm1858Kernel : Matrix (Fin 26) (Fin 2) (ZMod 1009) := fun i j =>
  (((#[0x3c73c, 0x35829, 0xa639e, 0xb534a, 0xa9fea, 0xbbeea, 0x41f55, 0x8b90e, 0xa6d65, 0x6969a, 0xf01fc, 0xb4521, 0xc77dd, 0x404bb, 0x432a8, 0x10c50, 0xe2d07, 0x2ee72, 0xd57ad, 0x61e6f, 0x2924f, 0x5a81a, 0xafc4d, 0xeb3bc, 0x1, 0x400] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW20Norm1858Ix : Fin 24 ⊕ Fin 2 ≃ Fin 26 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW20Norm1858Pivot : ∀ i j : Fin 24, (BandW20Norm1858R i (BandW20Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW20Norm1858Free : ∀ (i : Fin 24) (j : Fin 2), (BandW20Norm1858R i (BandW20Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW20Norm1858Kernel (BandW20Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW20Norm1858FreeRows : ∀ i j : Fin 2, BandW20Norm1858Kernel (BandW20Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW20Norm1858Pivot
#print axioms BandW20Norm1858Free
#print axioms BandW20Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
