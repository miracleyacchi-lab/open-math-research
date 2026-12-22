import BandW36Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW36Norm1858C : Matrix (Fin 24) (Fin 27) (ZMod 1009) := fun i j => (BandW36Norm1858B i j : ZMod 1009)
def BandW36Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW36Norm1858A i j : ZMod 1009)
def BandW36Norm1858Kernel : Matrix (Fin 27) (Fin 3) (ZMod 1009) := fun i j =>
  (((#[0x2095320d, 0x2abc2e71, 0x3ba9887c, 0x2a7ef5db, 0x12f506e9, 0x3981b776, 0x1a8ae39d, 0x1fc6badb, 0x4f1cb59, 0x115e5707, 0x35c516f8, 0x24a956e6, 0x35065660, 0x3bb49c2e, 0x1beeea8b, 0x2dd98918, 0xf716840, 0x1e404705, 0x50f7e1a, 0x22af1804, 0x6a964dd, 0x252e3a02, 0x1af460b6, 0x27744a1c, 0x1, 0x400, 0x100000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW36Norm1858Ix : Fin 24 ⊕ Fin 3 ≃ Fin 27 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW36Norm1858Pivot : ∀ i j : Fin 24, (BandW36Norm1858R i (BandW36Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW36Norm1858Free : ∀ (i : Fin 24) (j : Fin 3), (BandW36Norm1858R i (BandW36Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW36Norm1858Kernel (BandW36Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW36Norm1858FreeRows : ∀ i j : Fin 3, BandW36Norm1858Kernel (BandW36Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW36Norm1858Pivot
#print axioms BandW36Norm1858Free
#print axioms BandW36Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
