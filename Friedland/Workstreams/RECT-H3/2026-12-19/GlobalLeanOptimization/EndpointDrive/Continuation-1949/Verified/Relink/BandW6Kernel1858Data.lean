import BandW6Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW6Norm1858C : Matrix (Fin 24) (Fin 32) (ZMod 1009) := fun i j => (BandW6Norm1858B i j : ZMod 1009)
def BandW6Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW6Norm1858A i j : ZMod 1009)
def BandW6Norm1858Kernel : Matrix (Fin 32) (Fin 8) (ZMod 1009) := fun i j =>
  (((#[0x7119a201d838fa66372f, 0xe05b41daff5ed74804aa, 0x818ad3607b7d48c6a7f, 0x46f287deb8c8049796ce, 0x47b9f0831ac9dbb9ebd9, 0xe3ca03e5c9caabeb22b7, 0x90380faa529c4d9a39d, 0x6210f5dc5c09095c2342, 0x3f79f42c29237e21d2fd, 0xc38e2eb266a3b15e9561, 0x102bc29959d33d15d1a3, 0x3cd0b1bd789d872736d8, 0xb010414c15e76fd4e87a, 0x970c641786de0944881d, 0x46be3f32ffa087d8363e, 0x7787b7c0183307f3925f, 0x2200b93c0e7343aed238, 0xa7ace90897d12a265c5d, 0x48b741e3eb3e84c0219b, 0xe4dfcb79f0ac632de78a, 0x96ee1007a09fbd8b1d91, 0x50b561268d4b99d53d24, 0xe342bdf8d136495beddc, 0x83b4ab5d7ae9564e56fd, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW6Norm1858Ix : Fin 24 ⊕ Fin 8 ≃ Fin 32 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW6Norm1858Pivot : ∀ i j : Fin 24, (BandW6Norm1858R i (BandW6Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW6Norm1858Free : ∀ (i : Fin 24) (j : Fin 8), (BandW6Norm1858R i (BandW6Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW6Norm1858Kernel (BandW6Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW6Norm1858FreeRows : ∀ i j : Fin 8, BandW6Norm1858Kernel (BandW6Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW6Norm1858Pivot
#print axioms BandW6Norm1858Free
#print axioms BandW6Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
