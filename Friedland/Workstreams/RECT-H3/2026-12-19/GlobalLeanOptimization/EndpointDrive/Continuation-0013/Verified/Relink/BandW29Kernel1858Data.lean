import BandW29Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW29Norm1858C : Matrix (Fin 24) (Fin 30) (ZMod 1009) := fun i j => (BandW29Norm1858B i j : ZMod 1009)
def BandW29Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW29Norm1858A i j : ZMod 1009)
def BandW29Norm1858Kernel : Matrix (Fin 30) (Fin 6) (ZMod 1009) := fun i j =>
  (((#[0x1107b97432f13b0, 0x87df456999172da, 0x426e0c65e00da5b, 0xb5d7675016c288b, 0x249b8b632624c95, 0x182cd9337601de8, 0xb1ba4a9c45081b5, 0x88b69fa084cac74, 0x1eb8075d51b9e32, 0xe297ec0bab34832, 0x967a0d286268460, 0x5a21ab91cf6ef22, 0x2f9885ceea4125e, 0xd332c0edf56441, 0x73be1418a648623, 0x6727ae8bb6e61be, 0xe1405bfb68770df, 0xf6473335ac296f6, 0x90fa63ddc08f3a8, 0x6ca4d30c400749a, 0xd804665c2ea676c, 0x276b4d1e7ca9daa, 0xdd4818ecbb70943, 0xc1d09a976510552, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW29Norm1858Ix : Fin 24 ⊕ Fin 6 ≃ Fin 30 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW29Norm1858Pivot : ∀ i j : Fin 24, (BandW29Norm1858R i (BandW29Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW29Norm1858Free : ∀ (i : Fin 24) (j : Fin 6), (BandW29Norm1858R i (BandW29Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW29Norm1858Kernel (BandW29Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW29Norm1858FreeRows : ∀ i j : Fin 6, BandW29Norm1858Kernel (BandW29Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW29Norm1858Pivot
#print axioms BandW29Norm1858Free
#print axioms BandW29Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
