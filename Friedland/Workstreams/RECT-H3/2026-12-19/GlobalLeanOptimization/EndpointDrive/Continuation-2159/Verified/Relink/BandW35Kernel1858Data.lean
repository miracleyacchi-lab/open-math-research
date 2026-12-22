import BandW35Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW35Norm1858C : Matrix (Fin 24) (Fin 29) (ZMod 1009) := fun i j => (BandW35Norm1858B i j : ZMod 1009)
def BandW35Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW35Norm1858A i j : ZMod 1009)
def BandW35Norm1858Kernel : Matrix (Fin 29) (Fin 5) (ZMod 1009) := fun i j =>
  (((#[0x2f8d8f8101211, 0x25987e3832556, 0x22ade53542b43, 0x692075038562, 0x209882c335965, 0x4400b8810e29, 0x103be78f4e774, 0x8b2881438d94, 0x2a08c1df950fd, 0x373b94414206a, 0xbdd7bebf8daa, 0x8e4149a4854a, 0x2961cc9fdadad, 0x141b10757d03f, 0x269b32beb9909, 0x35f4ff81338a0, 0x3e2dc4c31da5c, 0x27504d9f274ac, 0x12a47f0dcf2b2, 0x84e764470a21, 0x13f34a7478c0f, 0xfbdfada45a3f, 0x22dccbdd97088, 0x3226df01df2b3, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW35Norm1858Ix : Fin 24 ⊕ Fin 5 ≃ Fin 29 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW35Norm1858Pivot : ∀ i j : Fin 24, (BandW35Norm1858R i (BandW35Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW35Norm1858Free : ∀ (i : Fin 24) (j : Fin 5), (BandW35Norm1858R i (BandW35Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW35Norm1858Kernel (BandW35Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW35Norm1858FreeRows : ∀ i j : Fin 5, BandW35Norm1858Kernel (BandW35Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW35Norm1858Pivot
#print axioms BandW35Norm1858Free
#print axioms BandW35Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
