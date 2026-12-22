import BandW28Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW28Norm1858C : Matrix (Fin 24) (Fin 32) (ZMod 1009) := fun i j => (BandW28Norm1858B i j : ZMod 1009)
def BandW28Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW28Norm1858A i j : ZMod 1009)
def BandW28Norm1858Kernel : Matrix (Fin 32) (Fin 8) (ZMod 1009) := fun i j =>
  (((#[0x222a41d2bf5fc6d59129, 0xd6bb3bba9f51d9394bea, 0xb9ad746902f9b58b2ce4, 0x8643f9268ed0496725c8, 0x797c54c5e6ba48bcf774, 0xadb3398309d1fc7c6316, 0x2d6e88af945bc64e833f, 0x2fd4d995ee08f26c6da, 0xd7fd77565f0146acea85, 0x76803d1ac719fe4b5101, 0xb05054225e993226e2f7, 0x2041c56da1dcb5c84ac1, 0xe508023e738d2b4ae00c, 0xf035f19b218b39f105a3, 0x7b8b142b0e844302d958, 0xe70f64c80c15cd5d4f04, 0x3db3cb26101a5ea107b0, 0x4d9fd4298fc332371e82, 0xd4fe1168e9de534e3588, 0x5de02d6f375830f3dc68, 0xab9df83867410457706d, 0xfbfe981787122ae888e8, 0x4af3c2e7e89fc395302d, 0x2bdbec6a1c88145ec3f0, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW28Norm1858Ix : Fin 24 ⊕ Fin 8 ≃ Fin 32 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW28Norm1858Pivot : ∀ i j : Fin 24, (BandW28Norm1858R i (BandW28Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW28Norm1858Free : ∀ (i : Fin 24) (j : Fin 8), (BandW28Norm1858R i (BandW28Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW28Norm1858Kernel (BandW28Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW28Norm1858FreeRows : ∀ i j : Fin 8, BandW28Norm1858Kernel (BandW28Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW28Norm1858Pivot
#print axioms BandW28Norm1858Free
#print axioms BandW28Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
