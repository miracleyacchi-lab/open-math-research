import BandW9Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW9Norm1858C : Matrix (Fin 24) (Fin 26) (ZMod 1009) := fun i j => (BandW9Norm1858B i j : ZMod 1009)
def BandW9Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW9Norm1858A i j : ZMod 1009)
def BandW9Norm1858Kernel : Matrix (Fin 26) (Fin 2) (ZMod 1009) := fun i j =>
  (((#[0x61b, 0xdc326, 0x1c6af, 0x345e0, 0x93b77, 0xa1674, 0xb490e, 0x2baa0, 0x7e628, 0x31ff, 0xd337f, 0xbae1, 0xaa2e1, 0x45ec6, 0xd42df, 0x8d087, 0xc7ef3, 0xbf984, 0x3668a, 0x375cc, 0x7a86a, 0x2089c, 0x6b4e7, 0xe3c54, 0x1, 0x400] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW9Norm1858Ix : Fin 24 ⊕ Fin 2 ≃ Fin 26 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW9Norm1858Pivot : ∀ i j : Fin 24, (BandW9Norm1858R i (BandW9Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW9Norm1858Free : ∀ (i : Fin 24) (j : Fin 2), (BandW9Norm1858R i (BandW9Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW9Norm1858Kernel (BandW9Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW9Norm1858FreeRows : ∀ i j : Fin 2, BandW9Norm1858Kernel (BandW9Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW9Norm1858Pivot
#print axioms BandW9Norm1858Free
#print axioms BandW9Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
