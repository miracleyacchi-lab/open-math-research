import BandW39Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW39Norm1858C : Matrix (Fin 24) (Fin 32) (ZMod 1009) := fun i j => (BandW39Norm1858B i j : ZMod 1009)
def BandW39Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW39Norm1858A i j : ZMod 1009)
def BandW39Norm1858Kernel : Matrix (Fin 32) (Fin 8) (ZMod 1009) := fun i j =>
  (((#[0xa00c215e1911b53ce19f, 0xfb872164d3327d123593, 0xcfdcbba43cf6a44f8fce, 0xfa6c046a119099c3cf63, 0x16ac1b0fa049afe28a19, 0x2326c5b8b3efb7593748, 0x7d4b4b7f348f3ab21598, 0x1b4c4e791da6d005343d, 0xe5d134e62653c237c6a0, 0xdacd90522cd2d4c0b69a, 0x2b1fd6f7eb6416987a29, 0x69218cadda40fa6317a2, 0xccfe69e065b801fb4455, 0x26916059b5ceb411f2b, 0x4aedea992080b3534456, 0x7c06356974c7d1d1e77a, 0x3be164ee24c81046f8c3, 0xb15b6704721466370f23, 0x29374abec7e17622de0d, 0x497b32aba77031503b4c, 0xcfda8fb7148d3c1a2890, 0x6f63f4d8be6f5fbdf6c8, 0xb0d27cc5bbc4558f835d, 0x3f39acd9626b6f79866f, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW39Norm1858Ix : Fin 24 ⊕ Fin 8 ≃ Fin 32 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW39Norm1858Pivot : ∀ i j : Fin 24, (BandW39Norm1858R i (BandW39Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW39Norm1858Free : ∀ (i : Fin 24) (j : Fin 8), (BandW39Norm1858R i (BandW39Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW39Norm1858Kernel (BandW39Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW39Norm1858FreeRows : ∀ i j : Fin 8, BandW39Norm1858Kernel (BandW39Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW39Norm1858Pivot
#print axioms BandW39Norm1858Free
#print axioms BandW39Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
