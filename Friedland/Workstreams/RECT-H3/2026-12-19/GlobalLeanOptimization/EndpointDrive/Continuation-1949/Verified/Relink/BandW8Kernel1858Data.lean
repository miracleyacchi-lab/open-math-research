import BandW8Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW8Norm1858C : Matrix (Fin 24) (Fin 28) (ZMod 1009) := fun i j => (BandW8Norm1858B i j : ZMod 1009)
def BandW8Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW8Norm1858A i j : ZMod 1009)
def BandW8Norm1858Kernel : Matrix (Fin 28) (Fin 4) (ZMod 1009) := fun i j =>
  (((#[0xac356a390, 0x9f1c07be97, 0xf546994a45, 0x2bd7f94a9c, 0x795a588040, 0xa7f63c50e8, 0xfa7cf428cc, 0xa4325b4cae, 0xe51f75e91c, 0x1e0251e92f, 0x72c9423406, 0x3325e807c9, 0x30f07e2724, 0x534fa926b2, 0xdc17bc1c50, 0x3a6e7d3bb2, 0x4f1d02dda, 0x809390c16a, 0x71718d8423, 0xe399ae47bc, 0x9a9fa93f82, 0x72f72040b5, 0x9c7c6d054b, 0x369d20baeb, 0x1, 0x400, 0x100000, 0x40000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW8Norm1858Ix : Fin 24 ⊕ Fin 4 ≃ Fin 28 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW8Norm1858Pivot : ∀ i j : Fin 24, (BandW8Norm1858R i (BandW8Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW8Norm1858Free : ∀ (i : Fin 24) (j : Fin 4), (BandW8Norm1858R i (BandW8Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW8Norm1858Kernel (BandW8Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW8Norm1858FreeRows : ∀ i j : Fin 4, BandW8Norm1858Kernel (BandW8Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW8Norm1858Pivot
#print axioms BandW8Norm1858Free
#print axioms BandW8Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
