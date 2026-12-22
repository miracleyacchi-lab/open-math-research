import BandW7Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW7Norm1858C : Matrix (Fin 24) (Fin 30) (ZMod 1009) := fun i j => (BandW7Norm1858B i j : ZMod 1009)
def BandW7Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW7Norm1858A i j : ZMod 1009)
def BandW7Norm1858Kernel : Matrix (Fin 30) (Fin 6) (ZMod 1009) := fun i j =>
  (((#[0xa00f6d3b0673fdc, 0x39518d0f8ab8dab, 0x14783c5e433ee7a, 0x7504bec76c17b34, 0xd9e3fd355a59dda, 0xb4aa4ec47346f97, 0xee645329004e62e, 0x384fa8beebae7d0, 0x2a085b4249c82ef, 0xd35aaf7929004bc, 0x10dfb6f8796e54a, 0x8f20035d6f7339d, 0x9691e5c9b660a0d, 0xb9e2abbed70d472, 0xea0850fe63f8250, 0x84438a7e6a19096, 0x6e4a0cd8eecd28d, 0x6575f31a5c73631, 0xddd8bbb35a50554, 0xa3f31ac5ca604c9, 0x8049ea98db80de1, 0x68e0933be3a9492, 0xac005b829cd289a, 0x7b6a1fae451053, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW7Norm1858Ix : Fin 24 ⊕ Fin 6 ≃ Fin 30 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW7Norm1858Pivot : ∀ i j : Fin 24, (BandW7Norm1858R i (BandW7Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW7Norm1858Free : ∀ (i : Fin 24) (j : Fin 6), (BandW7Norm1858R i (BandW7Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW7Norm1858Kernel (BandW7Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW7Norm1858FreeRows : ∀ i j : Fin 6, BandW7Norm1858Kernel (BandW7Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW7Norm1858Pivot
#print axioms BandW7Norm1858Free
#print axioms BandW7Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
