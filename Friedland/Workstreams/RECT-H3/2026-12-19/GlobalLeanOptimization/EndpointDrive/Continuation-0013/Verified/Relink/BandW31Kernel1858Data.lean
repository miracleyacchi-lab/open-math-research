import BandW31Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW31Norm1858C : Matrix (Fin 24) (Fin 26) (ZMod 1009) := fun i j => (BandW31Norm1858B i j : ZMod 1009)
def BandW31Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW31Norm1858A i j : ZMod 1009)
def BandW31Norm1858Kernel : Matrix (Fin 26) (Fin 2) (ZMod 1009) := fun i j =>
  (((#[0xb885c, 0x9fdd1, 0x30171, 0xa3700, 0xf2671, 0xbdf09, 0xa66d4, 0xbfcc, 0x632db, 0x5d067, 0x6a8c5, 0x6aa97, 0xd5f59, 0xb94f4, 0x9ddcb, 0xa1071, 0x53ecd, 0x85412, 0x5d4f4, 0x58c06, 0x71a5f, 0x7d77c, 0x171fe, 0x580b2, 0x1, 0x400] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW31Norm1858Ix : Fin 24 ⊕ Fin 2 ≃ Fin 26 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW31Norm1858Pivot : ∀ i j : Fin 24, (BandW31Norm1858R i (BandW31Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW31Norm1858Free : ∀ (i : Fin 24) (j : Fin 2), (BandW31Norm1858R i (BandW31Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW31Norm1858Kernel (BandW31Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW31Norm1858FreeRows : ∀ i j : Fin 2, BandW31Norm1858Kernel (BandW31Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW31Norm1858Pivot
#print axioms BandW31Norm1858Free
#print axioms BandW31Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
