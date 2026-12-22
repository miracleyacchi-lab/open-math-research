import BandW19Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW19Norm1858C : Matrix (Fin 24) (Fin 28) (ZMod 1009) := fun i j => (BandW19Norm1858B i j : ZMod 1009)
def BandW19Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW19Norm1858A i j : ZMod 1009)
def BandW19Norm1858Kernel : Matrix (Fin 28) (Fin 4) (ZMod 1009) := fun i j =>
  (((#[0x40dfba6d1a, 0x4ce43ed777, 0x59fb1354f3, 0x932b93e38, 0xfb070a7537, 0xd60bf00645, 0xd123542a07, 0x67e77f0e6f, 0x295d7f5d24, 0x4adb35b85, 0x4f909b1bc9, 0x13f8b48d53, 0xd15740552d, 0xdcc16a2cfe, 0x89ee1da1aa, 0x70fefd02d6, 0x283e66ba82, 0x8aa611a689, 0x39b1ecc71, 0x194f9a9ef, 0xe30d2137ee, 0x8c5ea36ca5, 0x4ffbf2b108, 0x6daa76ab2f, 0x1, 0x400, 0x100000, 0x40000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW19Norm1858Ix : Fin 24 ⊕ Fin 4 ≃ Fin 28 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW19Norm1858Pivot : ∀ i j : Fin 24, (BandW19Norm1858R i (BandW19Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW19Norm1858Free : ∀ (i : Fin 24) (j : Fin 4), (BandW19Norm1858R i (BandW19Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW19Norm1858Kernel (BandW19Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW19Norm1858FreeRows : ∀ i j : Fin 4, BandW19Norm1858Kernel (BandW19Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW19Norm1858Pivot
#print axioms BandW19Norm1858Free
#print axioms BandW19Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
