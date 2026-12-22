import BandW30Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW30Norm1858C : Matrix (Fin 24) (Fin 28) (ZMod 1009) := fun i j => (BandW30Norm1858B i j : ZMod 1009)
def BandW30Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW30Norm1858A i j : ZMod 1009)
def BandW30Norm1858Kernel : Matrix (Fin 28) (Fin 4) (ZMod 1009) := fun i j =>
  (((#[0x9c3ef9113b, 0xe1e5b11558, 0xcebba1f820, 0x112ccd1b32, 0x64dd829b34, 0xf8f021293a, 0x3a195de2b2, 0xeee31ee649, 0x8732c79fee, 0xd9263cb8da, 0x4163edde80, 0x7810152e4a, 0xd17bb4ce5c, 0xf0d9cc144d, 0x4c041531a7, 0x79e73272ec, 0x332bb2f2c9, 0xd52f1fa2a7, 0xa5ada06414, 0xe3cef3caad, 0xf7d8832598, 0xea581c7926, 0xa88073e924, 0x44217a4b92, 0x1, 0x400, 0x100000, 0x40000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW30Norm1858Ix : Fin 24 ⊕ Fin 4 ≃ Fin 28 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW30Norm1858Pivot : ∀ i j : Fin 24, (BandW30Norm1858R i (BandW30Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW30Norm1858Free : ∀ (i : Fin 24) (j : Fin 4), (BandW30Norm1858R i (BandW30Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW30Norm1858Kernel (BandW30Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW30Norm1858FreeRows : ∀ i j : Fin 4, BandW30Norm1858Kernel (BandW30Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW30Norm1858Pivot
#print axioms BandW30Norm1858Free
#print axioms BandW30Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
