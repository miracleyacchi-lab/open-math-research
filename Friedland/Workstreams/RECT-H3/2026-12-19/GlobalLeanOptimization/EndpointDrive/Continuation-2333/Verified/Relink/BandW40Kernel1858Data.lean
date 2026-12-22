import BandW40Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW40Norm1858C : Matrix (Fin 24) (Fin 30) (ZMod 1009) := fun i j => (BandW40Norm1858B i j : ZMod 1009)
def BandW40Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW40Norm1858A i j : ZMod 1009)
def BandW40Norm1858Kernel : Matrix (Fin 30) (Fin 6) (ZMod 1009) := fun i j =>
  (((#[0x6882152836e242f, 0x1787be5ceaf766a, 0x381baee86c65ac, 0x38775ca36ece51c, 0x3d7033c9be0ad8a, 0xc159430fca17802, 0x276fccd1144d624, 0xe92020c80b8f6c6, 0x3bdbd5bc039c165, 0x5db57fbcd1b16c6, 0x982f0c2ae4c029d, 0xfcffc557557535, 0x59babad8be214c, 0xe7e5b755f70e8b2, 0x7cd04149bd081bc, 0xc2d638e9cd11732, 0x41061762b1dfa17, 0xcad3281a83230b8, 0x356d0855f71912, 0xbcd67f95a862d93, 0x13219009f6aa7e6, 0xa7e6f32471b0b9d, 0x7e921da2e8d2eb4, 0x3845c0f6dd47ed9, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW40Norm1858Ix : Fin 24 ⊕ Fin 6 ≃ Fin 30 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW40Norm1858Pivot : ∀ i j : Fin 24, (BandW40Norm1858R i (BandW40Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW40Norm1858Free : ∀ (i : Fin 24) (j : Fin 6), (BandW40Norm1858R i (BandW40Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW40Norm1858Kernel (BandW40Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW40Norm1858FreeRows : ∀ i j : Fin 6, BandW40Norm1858Kernel (BandW40Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW40Norm1858Pivot
#print axioms BandW40Norm1858Free
#print axioms BandW40Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
