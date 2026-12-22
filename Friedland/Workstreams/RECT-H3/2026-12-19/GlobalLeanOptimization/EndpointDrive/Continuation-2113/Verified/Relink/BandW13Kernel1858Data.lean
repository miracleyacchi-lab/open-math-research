import BandW13Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW13Norm1858C : Matrix (Fin 24) (Fin 29) (ZMod 1009) := fun i j => (BandW13Norm1858B i j : ZMod 1009)
def BandW13Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW13Norm1858A i j : ZMod 1009)
def BandW13Norm1858Kernel : Matrix (Fin 29) (Fin 5) (ZMod 1009) := fun i j =>
  (((#[0x1da39989e2f49, 0x2104bb3306d13, 0x4c9c333ab6ac, 0x3d410a1c36c5f, 0x1591d176230d0, 0x125c97cd29266, 0x37d9a41601415, 0x22d107bbda621, 0x1d83e6267d750, 0x1afc7d203ae53, 0x25ef24b8646be, 0x2bc0601ca70e8, 0x3da4bedde0db7, 0x212e86f60c806, 0x3da999e30f42c, 0x299125abe94d0, 0x1236692825b2b, 0x2f660c36cb216, 0x1d5e498b7f1d9, 0x33795d4d41745, 0x21b41a960a6c7, 0xa4531dbf6a6c, 0x19d4cb7d761f7, 0x206a5a02b9d30, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW13Norm1858Ix : Fin 24 ⊕ Fin 5 ≃ Fin 29 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW13Norm1858Pivot : ∀ i j : Fin 24, (BandW13Norm1858R i (BandW13Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW13Norm1858Free : ∀ (i : Fin 24) (j : Fin 5), (BandW13Norm1858R i (BandW13Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW13Norm1858Kernel (BandW13Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW13Norm1858FreeRows : ∀ i j : Fin 5, BandW13Norm1858Kernel (BandW13Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW13Norm1858Pivot
#print axioms BandW13Norm1858Free
#print axioms BandW13Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
