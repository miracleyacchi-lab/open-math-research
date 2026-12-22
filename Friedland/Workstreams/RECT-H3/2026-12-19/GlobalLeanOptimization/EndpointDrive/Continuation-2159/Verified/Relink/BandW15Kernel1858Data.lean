import BandW15Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW15Norm1858C : Matrix (Fin 24) (Fin 25) (ZMod 1009) := fun i j => (BandW15Norm1858B i j : ZMod 1009)
def BandW15Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW15Norm1858A i j : ZMod 1009)
def BandW15Norm1858Kernel : Matrix (Fin 25) (Fin 1) (ZMod 1009) := fun i j =>
  (((#[0xa4, 0x3be, 0x153, 0x295, 0x2b3, 0x2d4, 0x1b1, 0x1d4, 0x21, 0x1b2, 0x277, 0x4f, 0x3b3, 0x263, 0x88, 0x2ce, 0xbf, 0x2fe, 0x5b, 0x311, 0x32d, 0x2d, 0x93, 0x1a5, 0x1] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW15Norm1858Ix : Fin 24 ⊕ Fin 1 ≃ Fin 25 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW15Norm1858Pivot : ∀ i j : Fin 24, (BandW15Norm1858R i (BandW15Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW15Norm1858Free : ∀ (i : Fin 24) (j : Fin 1), (BandW15Norm1858R i (BandW15Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW15Norm1858Kernel (BandW15Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW15Norm1858FreeRows : ∀ i j : Fin 1, BandW15Norm1858Kernel (BandW15Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW15Norm1858Pivot
#print axioms BandW15Norm1858Free
#print axioms BandW15Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
