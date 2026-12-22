import BandW27Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW27Norm1858C : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i j => (BandW27Norm1858B i j : ZMod 1009)
def BandW27Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW27Norm1858A i j : ZMod 1009)
def BandW27Norm1858Kernel : Matrix (Fin 34) (Fin 10) (ZMod 1009) := fun i j =>
  (((#[0xbad81d10e3ea86fcf22694096, 0xf9f75ec0b33fd8add949eec60, 0xcb6d815d2ddff389aa8dc71b8, 0x578f9193cc2fc55def9f76fe9, 0x8aa7a913473c80111d37ead24, 0x743d64f9660c94c559df6ca8e, 0x32ae83fb1833037392db9265a, 0x3eff8eb00722e4c3fd529c78, 0x395141f25c31112c642262baf, 0x947d05bb7dd327cc0c30c23e8, 0x47fd5fa0cb259d764fea9adb6, 0x2e4169036f4fae032b5c65e07, 0x2c8b166d716a01241fde6b715, 0x951b5f8cf882680a9176c9d92, 0x4083820f8ad9bdecd4dac4855, 0x4f505d8b516686cfb40f152cc, 0xa8612b114638455d426443e22, 0x23f9bb3e4396d5572ee31cf55, 0x1101c720f8adf06701f5adead, 0xab2b93f8ed90852721fab7a9a, 0x6e5b269fab8fc9545e2f4a863, 0xa9f5f086dac88de97c6c5f23, 0x59ba516ebdab22d6e89215f94, 0x902df7815c31a1d1a47902efb, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW27Norm1858Ix : Fin 24 ⊕ Fin 10 ≃ Fin 34 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW27Norm1858Pivot : ∀ i j : Fin 24, (BandW27Norm1858R i (BandW27Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW27Norm1858Free : ∀ (i : Fin 24) (j : Fin 10), (BandW27Norm1858R i (BandW27Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW27Norm1858Kernel (BandW27Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW27Norm1858FreeRows : ∀ i j : Fin 10, BandW27Norm1858Kernel (BandW27Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW27Norm1858Pivot
#print axioms BandW27Norm1858Free
#print axioms BandW27Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
