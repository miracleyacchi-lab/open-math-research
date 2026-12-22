import BandW17Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW17Norm1858C : Matrix (Fin 24) (Fin 32) (ZMod 1009) := fun i j => (BandW17Norm1858B i j : ZMod 1009)
def BandW17Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW17Norm1858A i j : ZMod 1009)
def BandW17Norm1858Kernel : Matrix (Fin 32) (Fin 8) (ZMod 1009) := fun i j =>
  (((#[0x3892e289b4b9b818907e, 0xaef7735436cdbac7434e, 0x845aeb04140f106b6ca8, 0xbafe553ef7cb7175da41, 0x942580dde6c9f9332545, 0x21b5210b93cdc252df6b, 0x67a2626ab31e08d96bcb, 0x87f62d4aa6635e619801, 0x7d916586fc9e61aabb28, 0xe85b85f7daeef4f0184a, 0x4eeeeded2897b6e79707, 0x235c316c692b5cd817ac, 0xcdbd442c47088455509b, 0x1b62b8b10757154d93a9, 0xcaead9a789d859246f09, 0xe1609f52915802c33e5, 0x564056daa2a1f738a62e, 0x6479d5dd5432c6ac2587, 0xe6f9f92d378877905c8e, 0xccd2857586d883777383, 0xa543fb0807bc96de0c86, 0x75c81cd86b9168985ac5, 0x73cab1a4ca88adbdbd1e, 0x1ff562bf2333679fa623, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW17Norm1858Ix : Fin 24 ⊕ Fin 8 ≃ Fin 32 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW17Norm1858Pivot : ∀ i j : Fin 24, (BandW17Norm1858R i (BandW17Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW17Norm1858Free : ∀ (i : Fin 24) (j : Fin 8), (BandW17Norm1858R i (BandW17Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW17Norm1858Kernel (BandW17Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW17Norm1858FreeRows : ∀ i j : Fin 8, BandW17Norm1858Kernel (BandW17Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW17Norm1858Pivot
#print axioms BandW17Norm1858Free
#print axioms BandW17Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
