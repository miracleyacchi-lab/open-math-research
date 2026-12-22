import BandW25Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW25Norm1858C : Matrix (Fin 24) (Fin 27) (ZMod 1009) := fun i j => (BandW25Norm1858B i j : ZMod 1009)
def BandW25Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW25Norm1858A i j : ZMod 1009)
def BandW25Norm1858Kernel : Matrix (Fin 27) (Fin 3) (ZMod 1009) := fun i j =>
  (((#[0x2c66470e, 0x2dc651d6, 0x2c1b233a, 0x1b73cf7f, 0x24dda629, 0xb758547, 0x3910e0fb, 0x34b032e0, 0x762bf00, 0x383ec144, 0x9e86c51, 0x58d6728, 0x6ddb4ee, 0x679adc8, 0x3287df98, 0x1833fce, 0x231decc, 0x2cf1ee55, 0x28d05971, 0x1a071633, 0x270bc71a, 0x3c451ce2, 0x252d43d1, 0x29f73f2d, 0x1, 0x400, 0x100000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW25Norm1858Ix : Fin 24 ⊕ Fin 3 ≃ Fin 27 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW25Norm1858Pivot : ∀ i j : Fin 24, (BandW25Norm1858R i (BandW25Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW25Norm1858Free : ∀ (i : Fin 24) (j : Fin 3), (BandW25Norm1858R i (BandW25Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW25Norm1858Kernel (BandW25Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW25Norm1858FreeRows : ∀ i j : Fin 3, BandW25Norm1858Kernel (BandW25Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW25Norm1858Pivot
#print axioms BandW25Norm1858Free
#print axioms BandW25Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
