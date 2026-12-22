import BandW5Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW5Norm1858C : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i j => (BandW5Norm1858B i j : ZMod 1009)
def BandW5Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW5Norm1858A i j : ZMod 1009)
def BandW5Norm1858Kernel : Matrix (Fin 34) (Fin 10) (ZMod 1009) := fun i j =>
  (((#[0x3b83ec413633b23299bd1606b, 0x46b3a203b008b0584203f9374, 0x112c6ba72e2ec5a86d53673c6, 0x8e41790e4398dabc866e5a9ef, 0x992653b5c54858bc4a92f42e, 0xf823168dc63c3dc3e442b944d, 0x43dbd604f8e0ac70ee2d9fae4, 0x2deecea9e710bf8bb0d5f1d6, 0x46f5ae7bc9aec6a8a07983d6f, 0x4a04c2941df2bb73daa6a40e, 0x8be6f0314ac65e81e783273e5, 0xa83bd548a6099d2180a34f834, 0xe9b40a794e510133ac5cf9920, 0x9c5449782362578028bebbcf2, 0x972cf48d21f603d4034b91e22, 0x1c9119a996a117678f83563a0, 0xb881ae05b75acb75d422ade95, 0xc9774056df811ce92d91ab9ef, 0xa8ec847a673bd8d687930dc08, 0x52c47684b2f1c722b3462fb7d, 0x89ba48e391419a209d0d05a46, 0x9f0b1175465d01ecd5e826506, 0xa31dcb4c71a6ec243dee37820, 0xe21d0b639e0e1fa4949f7de0a, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW5Norm1858Ix : Fin 24 ⊕ Fin 10 ≃ Fin 34 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW5Norm1858Pivot : ∀ i j : Fin 24, (BandW5Norm1858R i (BandW5Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW5Norm1858Free : ∀ (i : Fin 24) (j : Fin 10), (BandW5Norm1858R i (BandW5Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW5Norm1858Kernel (BandW5Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW5Norm1858FreeRows : ∀ i j : Fin 10, BandW5Norm1858Kernel (BandW5Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW5Norm1858Pivot
#print axioms BandW5Norm1858Free
#print axioms BandW5Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
