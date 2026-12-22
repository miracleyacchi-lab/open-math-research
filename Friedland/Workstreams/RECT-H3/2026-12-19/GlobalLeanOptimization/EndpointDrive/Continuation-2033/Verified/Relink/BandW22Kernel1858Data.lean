import BandW22Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW22Norm1858C : Matrix (Fin 24) (Fin 33) (ZMod 1009) := fun i j => (BandW22Norm1858B i j : ZMod 1009)
def BandW22Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW22Norm1858A i j : ZMod 1009)
def BandW22Norm1858Kernel : Matrix (Fin 33) (Fin 9) (ZMod 1009) := fun i j =>
  (((#[0x6a9f8329ad75d7149d4cdd, 0x1ce731fec88a87ee38a85e0, 0x4cb75db52f05f5020b1ce0, 0x265d9a35a82893b8de376ae, 0xe704571eb804e44546b2c2, 0x13b026e99c16956a3cb7451, 0x2531d8f1677a0bc6ddf833d, 0x17603e74ba2b8241ba66090, 0x3332bc159cb63be4c71b5e4, 0x10d46447a0578b8de692985, 0x19ad8bd49c315a1623c4053, 0x8107ba8b1e9a2398795eeb, 0x6b9221cc012021614772f6, 0xda984615a80540d2d8373f, 0x1793923d4181e19768b0f3b, 0x2c1c7fcfae1751b5cd93ad5, 0x91994dad2af49573276b95, 0xc2611520b2f6436af17bee, 0x3a0e19224ccc129d20a5e34, 0x3572c2fc8fb737a5a49bece, 0x388a274056aea78baebb5ab, 0x413ce51be803e330cc6982, 0x22235caa5803d9ade1720fa, 0x1df07141f655ec01c43213, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW22Norm1858Ix : Fin 24 ⊕ Fin 9 ≃ Fin 33 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW22Norm1858Pivot : ∀ i j : Fin 24, (BandW22Norm1858R i (BandW22Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW22Norm1858Free : ∀ (i : Fin 24) (j : Fin 9), (BandW22Norm1858R i (BandW22Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW22Norm1858Kernel (BandW22Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW22Norm1858FreeRows : ∀ i j : Fin 9, BandW22Norm1858Kernel (BandW22Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW22Norm1858Pivot
#print axioms BandW22Norm1858Free
#print axioms BandW22Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
