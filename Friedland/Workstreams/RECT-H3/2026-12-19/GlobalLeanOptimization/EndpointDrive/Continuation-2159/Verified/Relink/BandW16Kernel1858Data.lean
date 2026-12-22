import BandW16Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW16Norm1858C : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i j => (BandW16Norm1858B i j : ZMod 1009)
def BandW16Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW16Norm1858A i j : ZMod 1009)
def BandW16Norm1858Kernel : Matrix (Fin 34) (Fin 10) (ZMod 1009) := fun i j =>
  (((#[0xf6d47c1cf20de578250156938, 0x6427763da49fe8599343177b7, 0x3d4c49bf7abe06c96c6d08ea2, 0x3eb2977d6aed80e48b0ad91e6, 0x3f2d150a2b9ad99cf51869e09, 0x4264da077f1c0dd4d3ae41e85, 0xb74c68b41c480f42fba907a18, 0xbad5953690310d6da8e6670f3, 0xcf3592bc73b6402129dcb4e44, 0x8875f23456c8a423c66e436e1, 0x3b7312513b3f2d8e445a97e63, 0x1fe1e55502370edb47412678e, 0x3364cd1744731e6851bce269a, 0xc2a1b70b82641429f1281c2e, 0x22dd6a162f2b7313e65b4aa58, 0x1c80abd9004d742b2f98f3f31, 0x1d00beafaeda3eddfb8c48179, 0x56f13b99e2d49d0e796fc9288, 0x2095cd4be53df498c2547b3e5, 0x5020a3a4dbeca1f704dbabbb1, 0x5d51608a14078b2b4dc7d9b67, 0x319fe72d608727a542d3b0b9a, 0x7e36e96a8703e361552b97df6, 0xde7e403fea0d6a44de2f391df, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW16Norm1858Ix : Fin 24 ⊕ Fin 10 ≃ Fin 34 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW16Norm1858Pivot : ∀ i j : Fin 24, (BandW16Norm1858R i (BandW16Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW16Norm1858Free : ∀ (i : Fin 24) (j : Fin 10), (BandW16Norm1858R i (BandW16Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW16Norm1858Kernel (BandW16Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW16Norm1858FreeRows : ∀ i j : Fin 10, BandW16Norm1858Kernel (BandW16Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW16Norm1858Pivot
#print axioms BandW16Norm1858Free
#print axioms BandW16Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
