import BandW34Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW34Norm1858C : Matrix (Fin 24) (Fin 31) (ZMod 1009) := fun i j => (BandW34Norm1858B i j : ZMod 1009)
def BandW34Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW34Norm1858A i j : ZMod 1009)
def BandW34Norm1858Kernel : Matrix (Fin 31) (Fin 7) (ZMod 1009) := fun i j =>
  (((#[0x327c03eefa70a54ee8, 0x34e2507c01d0fa319f, 0x2b3a72be6c2136ac1e, 0x2391bbdd10667ece56, 0x24f3e9ee9f6dd73b82, 0x18c29f646d7c788ad4, 0x25397e36c678646496, 0x281fc15b8a0a690ac2, 0x24908491294577eb05, 0x2c289403ab6cb29162, 0x8e4e1a3d39d9fb9cc, 0xa68c5071d56f2a7a7, 0x1d9f059abcc96ba174, 0x25eacf4b3e1be4874b, 0x6e6987b1a20ec6aa9, 0x2bf5d4e439613652bb, 0x281fb7c5e5010bdfa9, 0xbebaf02957eaae6e4, 0xf463d0b9e20f6865a, 0x3109224a03d9919c7a, 0xf0cfd9ad69b31b05b, 0x131583a1c2d7dba0ca, 0xe2c6cce1f46f9c4a2, 0x20d4dba6b92da36b79, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW34Norm1858Ix : Fin 24 ⊕ Fin 7 ≃ Fin 31 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW34Norm1858Pivot : ∀ i j : Fin 24, (BandW34Norm1858R i (BandW34Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW34Norm1858Free : ∀ (i : Fin 24) (j : Fin 7), (BandW34Norm1858R i (BandW34Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW34Norm1858Kernel (BandW34Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW34Norm1858FreeRows : ∀ i j : Fin 7, BandW34Norm1858Kernel (BandW34Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW34Norm1858Pivot
#print axioms BandW34Norm1858Free
#print axioms BandW34Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
