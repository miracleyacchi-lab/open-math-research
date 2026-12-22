import BandW3Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW3Norm1858C : Matrix (Fin 24) (Fin 27) (ZMod 1009) := fun i j => (BandW3Norm1858B i j : ZMod 1009)
def BandW3Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW3Norm1858A i j : ZMod 1009)
def BandW3Norm1858Kernel : Matrix (Fin 27) (Fin 3) (ZMod 1009) := fun i j =>
  (((#[0x544607b, 0x3084c0f0, 0x38a8682b, 0x6af2e82, 0x372e8f86, 0x33570439, 0x2a524740, 0x1914ff93, 0x3699fb16, 0x298931be, 0x30306529, 0x302e859, 0x1becd47d, 0x216efa92, 0x13a22daa, 0xf11ae51, 0x3eaabf73, 0x218ce711, 0x3d6cffd9, 0xe95004c, 0x10b79a6f, 0x290f3831, 0x185dde12, 0x22cb200d, 0x1, 0x400, 0x100000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW3Norm1858Ix : Fin 24 ⊕ Fin 3 ≃ Fin 27 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW3Norm1858Pivot : ∀ i j : Fin 24, (BandW3Norm1858R i (BandW3Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW3Norm1858Free : ∀ (i : Fin 24) (j : Fin 3), (BandW3Norm1858R i (BandW3Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW3Norm1858Kernel (BandW3Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW3Norm1858FreeRows : ∀ i j : Fin 3, BandW3Norm1858Kernel (BandW3Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW3Norm1858Pivot
#print axioms BandW3Norm1858Free
#print axioms BandW3Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
