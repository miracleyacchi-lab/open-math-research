import BandW26Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW26Norm1858C : Matrix (Fin 24) (Fin 25) (ZMod 1009) := fun i j => (BandW26Norm1858B i j : ZMod 1009)
def BandW26Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW26Norm1858A i j : ZMod 1009)
def BandW26Norm1858Kernel : Matrix (Fin 25) (Fin 1) (ZMod 1009) := fun i j =>
  (((#[0x2cc, 0x2ee, 0x34b, 0x2ef, 0x3e4, 0x218, 0x1b9, 0x35d, 0x1f4, 0x394, 0x155, 0x2bc, 0x270, 0xd0, 0xa2, 0x252, 0x46, 0xf4, 0x216, 0xcd, 0x28a, 0x79, 0x351, 0x209, 0x1] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW26Norm1858Ix : Fin 24 ⊕ Fin 1 ≃ Fin 25 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW26Norm1858Pivot : ∀ i j : Fin 24, (BandW26Norm1858R i (BandW26Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW26Norm1858Free : ∀ (i : Fin 24) (j : Fin 1), (BandW26Norm1858R i (BandW26Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW26Norm1858Kernel (BandW26Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW26Norm1858FreeRows : ∀ i j : Fin 1, BandW26Norm1858Kernel (BandW26Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW26Norm1858Pivot
#print axioms BandW26Norm1858Free
#print axioms BandW26Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
