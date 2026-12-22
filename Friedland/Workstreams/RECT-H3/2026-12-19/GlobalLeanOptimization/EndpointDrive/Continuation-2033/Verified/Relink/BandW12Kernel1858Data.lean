import BandW12Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW12Norm1858C : Matrix (Fin 24) (Fin 31) (ZMod 1009) := fun i j => (BandW12Norm1858B i j : ZMod 1009)
def BandW12Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW12Norm1858A i j : ZMod 1009)
def BandW12Norm1858Kernel : Matrix (Fin 31) (Fin 7) (ZMod 1009) := fun i j =>
  (((#[0x283c52d399d7d77a4f, 0x351e5b1a46366d4c27, 0x829340c758861ec8e, 0x2236a78b928cab8642, 0x23244190fc0321e299, 0x25e080e88a0fec3163, 0x1e0ce8fc109fcdc221, 0x1b8f7d3c0ed0ea3275, 0x265ddd0b97b386aad8, 0x3d6f14cfc1ec7879df, 0x129d8fa0d66a37684f, 0x571795ebf179625f6, 0x3e83d3d53ebaababe0, 0x31aa8c0ea47abae58d, 0x90ceeeed401ebf492, 0x287a29313481d1b9f6, 0x2274a431ec8fac440a, 0x1383571f3f79b45083, 0x3633f91042aba81f01, 0x2bae5cdb9511899b6, 0x1ac03df1a12390f8dc, 0xb06e0f50e41092592, 0x167d849775823e7f92, 0x25441b01a2b1d7adb9, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW12Norm1858Ix : Fin 24 ⊕ Fin 7 ≃ Fin 31 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW12Norm1858Pivot : ∀ i j : Fin 24, (BandW12Norm1858R i (BandW12Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW12Norm1858Free : ∀ (i : Fin 24) (j : Fin 7), (BandW12Norm1858R i (BandW12Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW12Norm1858Kernel (BandW12Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW12Norm1858FreeRows : ∀ i j : Fin 7, BandW12Norm1858Kernel (BandW12Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW12Norm1858Pivot
#print axioms BandW12Norm1858Free
#print axioms BandW12Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
