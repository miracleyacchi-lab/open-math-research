import BandW1Norm1858Exact1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW1Norm1858C : Matrix (Fin 24) (Fin 31) (ZMod 1009) := fun i j => (BandW1Norm1858B i j : ZMod 1009)
def BandW1Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW1Norm1858A i j : ZMod 1009)
def BandW1Norm1858Kernel : Matrix (Fin 31) (Fin 7) (ZMod 1009) := fun i j =>
  (((#[0x1a7b60609b4ad9a323, 0x3526897f887776be94, 0x1b8864bcf781f592c5, 0x1bd7400dab2781c396, 0xf96e7e22a48c0735f, 0x2c561e6bee195cd1cf, 0x1a341cd85c4682e6d1, 0x2aeded5969dfa3de10, 0x28b233429f6d0cb70f, 0x1c47f22f6d851acf04, 0x2e5145de4fc31877aa, 0x61a8ae038e582e9c8, 0xa2e6ff029f69e49ab, 0x381be288a8033aa17f, 0x28a4c952157c083d1f, 0x15f13e6c3a0048acd4, 0x1b06aab656fb82ad2c, 0x1aae2979ae4481a095, 0x27ca5a327b820c235d, 0x37f8bb4dfc113345f4, 0x3a63d9ff31bc4fb447, 0x2226d8b633a8260744, 0x2d5d86f1cc997eff47, 0xf63b9bff933ee2ce5, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW1Norm1858Ix : Fin 24 ⊕ Fin 7 ≃ Fin 31 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW1Norm1858Pivot : ∀ i j : Fin 24, (BandW1Norm1858R i (BandW1Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW1Norm1858Free : ∀ (i : Fin 24) (j : Fin 7), (BandW1Norm1858R i (BandW1Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW1Norm1858Kernel (BandW1Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW1Norm1858FreeRows : ∀ i j : Fin 7, BandW1Norm1858Kernel (BandW1Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW1Norm1858Pivot
#print axioms BandW1Norm1858Free
#print axioms BandW1Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
