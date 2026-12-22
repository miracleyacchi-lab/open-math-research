import BandW23Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW23Norm1858C : Matrix (Fin 24) (Fin 31) (ZMod 1009) := fun i j => (BandW23Norm1858B i j : ZMod 1009)
def BandW23Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW23Norm1858A i j : ZMod 1009)
def BandW23Norm1858Kernel : Matrix (Fin 31) (Fin 7) (ZMod 1009) := fun i j =>
  (((#[0xa42034b3fb63becd1, 0x9d9b0e00bbaa2afb3, 0x242a66be72189dc42b, 0x7d2b73f8e8c60e5ce, 0x2ae7bc524c17d0d79, 0x109b5cfa15eb24b0f, 0x264922b4f547b460c7, 0x78881f1f8e721723d, 0x1436ad4afa192c2ae6, 0xe76e448aa94d9ba06, 0x9e7b149bc3a69cbe3, 0x110ab5eef11a8d1257, 0x198369f4f718796856, 0x178e47f0fb939b4d19, 0x2ab689983a28c9dc33, 0x15f460b70d26db56d7, 0x104a46ed2021331782, 0x18849837c069eec475, 0x974e88489aff13958, 0xfa7fd7011d6b1b519, 0x2cdcf55450c40f0f5f, 0xb4ecdf277a368b5e, 0x184986a9006ddfa173, 0x1a57263c593712d478, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW23Norm1858Ix : Fin 24 ⊕ Fin 7 ≃ Fin 31 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW23Norm1858Pivot : ∀ i j : Fin 24, (BandW23Norm1858R i (BandW23Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW23Norm1858Free : ∀ (i : Fin 24) (j : Fin 7), (BandW23Norm1858R i (BandW23Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW23Norm1858Kernel (BandW23Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW23Norm1858FreeRows : ∀ i j : Fin 7, BandW23Norm1858Kernel (BandW23Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW23Norm1858Pivot
#print axioms BandW23Norm1858Free
#print axioms BandW23Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
