import BandW38Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW38Norm1858C : Matrix (Fin 24) (Fin 34) (ZMod 1009) := fun i j => (BandW38Norm1858B i j : ZMod 1009)
def BandW38Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW38Norm1858A i j : ZMod 1009)
def BandW38Norm1858Kernel : Matrix (Fin 34) (Fin 10) (ZMod 1009) := fun i j =>
  (((#[0x2fd550823a07360f14bc711d8, 0x895beec65b059d812c43079bd, 0xa0e7e3a5b3ffe2d9c8d002b7, 0x118afa8c601ab95b39c4bcc0e, 0x699d92f674f25cca925773396, 0x7df574c215576920ff2ff3ddb, 0x973ab389bcaadd70fc92a567b, 0xcfdcef26921d5648595c1d2d4, 0xfae36bc798691994a10de5970, 0x94a2b7b1b1694a868af005f1d, 0x98a32f90279a4c693cf9ee10b, 0x6e99feee574cb5db3ad674ad4, 0xc21deda63c61dbfb6e40ace6d, 0xcef3a09a68a2cbef500075595, 0xca943b67ed207abc25213f5d8, 0x5fd7d9f6862b343b901cef54b, 0x8a12fe69f4a7a0253c30a4cc0, 0xe885fee58b6297a9679e9d34a, 0xc03189e54d60e3450d69ef696, 0xf76000d7bdeceb5a8614bd81d, 0xb8e5a64eaa1ffabe0819424d7, 0x38e53226ba9a3c38816cd169b, 0x780656cbd89044578e6a91b, 0xd4c1edc8fd736647e5d8b2828, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000, 0x40000000000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW38Norm1858Ix : Fin 24 ⊕ Fin 10 ≃ Fin 34 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW38Norm1858Pivot : ∀ i j : Fin 24, (BandW38Norm1858R i (BandW38Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW38Norm1858Free : ∀ (i : Fin 24) (j : Fin 10), (BandW38Norm1858R i (BandW38Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW38Norm1858Kernel (BandW38Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW38Norm1858FreeRows : ∀ i j : Fin 10, BandW38Norm1858Kernel (BandW38Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW38Norm1858Pivot
#print axioms BandW38Norm1858Free
#print axioms BandW38Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
