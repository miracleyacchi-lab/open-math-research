import BandW24Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW24Norm1858C : Matrix (Fin 24) (Fin 29) (ZMod 1009) := fun i j => (BandW24Norm1858B i j : ZMod 1009)
def BandW24Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW24Norm1858A i j : ZMod 1009)
def BandW24Norm1858Kernel : Matrix (Fin 29) (Fin 5) (ZMod 1009) := fun i j =>
  (((#[0x2e0bd41c5f632, 0x3ad70ac3f82b0, 0x35d0334f00aec, 0x1d067de5a79ab, 0x2bf875a0e68eb, 0x2cb9a67c500b7, 0x2b031cc57bce, 0x3e0b97d48e90c, 0x35d35e152fa7b, 0x26740538184c9, 0x304ab8b3b8967, 0x83644d1a0313, 0x39247cf40b439, 0x37698e5912f6d, 0x3352c9611e0f6, 0x1e7204d8d341d, 0x365b7a6f28c44, 0x25139e1e1af6e, 0x3047fdf66b6e0, 0xe7d05681eb25, 0x18fcc322b1e05, 0x27839539afa96, 0x2d354d4e90393, 0xc04fdb906480, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW24Norm1858Ix : Fin 24 ⊕ Fin 5 ≃ Fin 29 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW24Norm1858Pivot : ∀ i j : Fin 24, (BandW24Norm1858R i (BandW24Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW24Norm1858Free : ∀ (i : Fin 24) (j : Fin 5), (BandW24Norm1858R i (BandW24Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW24Norm1858Kernel (BandW24Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW24Norm1858FreeRows : ∀ i j : Fin 5, BandW24Norm1858Kernel (BandW24Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW24Norm1858Pivot
#print axioms BandW24Norm1858Free
#print axioms BandW24Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
