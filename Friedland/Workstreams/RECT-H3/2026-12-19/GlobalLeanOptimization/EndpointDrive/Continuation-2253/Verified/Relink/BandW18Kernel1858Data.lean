import BandW18Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW18Norm1858C : Matrix (Fin 24) (Fin 30) (ZMod 1009) := fun i j => (BandW18Norm1858B i j : ZMod 1009)
def BandW18Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW18Norm1858A i j : ZMod 1009)
def BandW18Norm1858Kernel : Matrix (Fin 30) (Fin 6) (ZMod 1009) := fun i j =>
  (((#[0x56d41c542167d28, 0x96527386928d3b8, 0xdc898e442d600b7, 0x13f0ac97cf9124e, 0xdb93650ceba928e, 0xd061096b1a9d2b, 0x81f976a34cc2529, 0x53ba83655350e05, 0xfbc778f7b2946ca, 0x60b9aabb44e3170, 0xbf1540c5a4c75a3, 0x795df90d12a4cd3, 0x96e888d7186ee9c, 0xb24175dbe6d900d, 0xe926d488a2db4af, 0xbed59c55aae998a, 0x355237781dae45c, 0x4911946d36d8e79, 0x12e7c68f40e54f6, 0x7b36f94a537eb51, 0x38709135c57a3be, 0xdb2be0bfc5804ea, 0x34bc66fa5b78e8d, 0xd257bcd9a7734ad, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW18Norm1858Ix : Fin 24 ⊕ Fin 6 ≃ Fin 30 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW18Norm1858Pivot : ∀ i j : Fin 24, (BandW18Norm1858R i (BandW18Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW18Norm1858Free : ∀ (i : Fin 24) (j : Fin 6), (BandW18Norm1858R i (BandW18Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW18Norm1858Kernel (BandW18Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW18Norm1858FreeRows : ∀ i j : Fin 6, BandW18Norm1858Kernel (BandW18Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW18Norm1858Pivot
#print axioms BandW18Norm1858Free
#print axioms BandW18Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
