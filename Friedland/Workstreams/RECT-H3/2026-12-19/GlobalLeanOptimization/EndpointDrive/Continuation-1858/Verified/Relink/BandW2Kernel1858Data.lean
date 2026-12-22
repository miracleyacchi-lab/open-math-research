import BandW2Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW2Norm1858C : Matrix (Fin 24) (Fin 29) (ZMod 1009) := fun i j => (BandW2Norm1858B i j : ZMod 1009)
def BandW2Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW2Norm1858A i j : ZMod 1009)
def BandW2Norm1858Kernel : Matrix (Fin 29) (Fin 5) (ZMod 1009) := fun i j =>
  (((#[0x3dac4af77dcc5, 0x22b21a636c7ea, 0xf67651f97d85, 0x237817e4a57de, 0x376f3fa12ffd7, 0x3c6889823cd09, 0x1254c2eaed175, 0x3b6a9a7eda167, 0x657d747cfd02, 0xd2f10803b251, 0xe58820eefae5, 0x1efcf75602c9b, 0x79fb269a3472, 0x4818f3d32f86, 0xe82007701cb1, 0x16cc5656e0b8d, 0x32bb4eaaf9f88, 0x5fbbcc201b2b, 0x383478ec5303, 0x364f7ad91a4ce, 0x2c07e6f688942, 0x4c771c776502, 0x2ede21e1b973a, 0x1f578dba97537, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW2Norm1858Ix : Fin 24 ⊕ Fin 5 ≃ Fin 29 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW2Norm1858Pivot : ∀ i j : Fin 24, (BandW2Norm1858R i (BandW2Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW2Norm1858Free : ∀ (i : Fin 24) (j : Fin 5), (BandW2Norm1858R i (BandW2Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW2Norm1858Kernel (BandW2Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW2Norm1858FreeRows : ∀ i j : Fin 5, BandW2Norm1858Kernel (BandW2Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW2Norm1858Pivot
#print axioms BandW2Norm1858Free
#print axioms BandW2Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
