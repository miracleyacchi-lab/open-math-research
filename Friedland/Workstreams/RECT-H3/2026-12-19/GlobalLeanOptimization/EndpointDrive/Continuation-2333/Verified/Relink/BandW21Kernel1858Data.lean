import BandW21Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW21Norm1858C : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW21Norm1858B i j : ZMod 1009)
def BandW21Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW21Norm1858A i j : ZMod 1009)
def BandW21Norm1858Kernel : Matrix (Fin 24) (Fin 0) (ZMod 1009) := fun i j =>
  (((#[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW21Norm1858Ix : Fin 24 ⊕ Fin 0 ≃ Fin 24 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW21Norm1858Pivot : ∀ i j : Fin 24, (BandW21Norm1858R i (BandW21Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW21Norm1858Free : ∀ (i : Fin 24) (j : Fin 0), (BandW21Norm1858R i (BandW21Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW21Norm1858Kernel (BandW21Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW21Norm1858FreeRows : ∀ i j : Fin 0, BandW21Norm1858Kernel (BandW21Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW21Norm1858Pivot
#print axioms BandW21Norm1858Free
#print axioms BandW21Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
