import BandW33Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW33Norm1858C : Matrix (Fin 24) (Fin 33) (ZMod 1009) := fun i j => (BandW33Norm1858B i j : ZMod 1009)
def BandW33Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW33Norm1858A i j : ZMod 1009)
def BandW33Norm1858Kernel : Matrix (Fin 33) (Fin 9) (ZMod 1009) := fun i j =>
  (((#[0x36365f3458490a1a674183a, 0x2e0f1e57e51e792d3f384c9, 0x2e8ba6189808b0bec387248, 0x3b80f5c775d223d3927843c, 0x11d5b832b3a8d7e9c337954, 0x376c9f15c38cffb671b6946, 0x14b7101946367b0e741ddbc, 0xd282a577c58cc16dfc135f, 0x36bded4708e19f8bf0d4bda, 0x2cf2d91b71c41865457730a, 0xdd87a0d6c5b17f78216d0, 0x2b320ee82ca3efbf67a7ad0, 0x2442da8f7e0a142f5295da4, 0x1a2f026f50be31da7a7e01b, 0x15af7f2a74db3b3308bfef7, 0x1371af20e773ae75e3ab699, 0x35732aeb673a1cbeecb5557, 0x20ea7474a7618465b64d18, 0x7ce1f774c8dac5ad4b25c8, 0x17179db30a5ac4372afada6, 0x20eb5ab7eb9a65b3de94036, 0x2b842b414261b98e32f0315, 0x2c5620f1bee646595830fed, 0x76bfa5ae44a5cd74fca7c4, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW33Norm1858Ix : Fin 24 ⊕ Fin 9 ≃ Fin 33 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW33Norm1858Pivot : ∀ i j : Fin 24, (BandW33Norm1858R i (BandW33Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW33Norm1858Free : ∀ (i : Fin 24) (j : Fin 9), (BandW33Norm1858R i (BandW33Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW33Norm1858Kernel (BandW33Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW33Norm1858FreeRows : ∀ i j : Fin 9, BandW33Norm1858Kernel (BandW33Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW33Norm1858Pivot
#print axioms BandW33Norm1858Free
#print axioms BandW33Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
