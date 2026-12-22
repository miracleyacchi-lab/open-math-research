import BandW11Norm1858Fast1858
import BandNormalizedKernelBridge1200

namespace RectangularH3.LowDeficit.BAND
open RectangularH3.Packet.G29Packed
open Matrix
open scoped BigOperators Matrix


def BandW11Norm1858C : Matrix (Fin 24) (Fin 33) (ZMod 1009) := fun i j => (BandW11Norm1858B i j : ZMod 1009)
def BandW11Norm1858L : Matrix (Fin 24) (Fin 24) (ZMod 1009) := fun i j => (BandW11Norm1858A i j : ZMod 1009)
def BandW11Norm1858Kernel : Matrix (Fin 33) (Fin 9) (ZMod 1009) := fun i j =>
  (((#[0x1bd07d541255d042b32725e, 0x34fe412ff9cc056b144b966, 0x13199b9f300058cfc4cb8ac, 0x19712e244ea08dfaee3456f, 0x19c5f17b00277ba5ba100f4, 0x2ae9f63636b3b7a6bcec147, 0x3c664930f7cee3273715e24, 0x39d547ddf8b72300a46e4ca, 0x19c49e649d00e6696006c81, 0x32b7e5ee81b6674d6a7bf42, 0x486243d2781b45b72cd28e, 0x317e9e104437f8f946228f9, 0x220e51b978562c154c318b7, 0x2540e35c7cb65c2c08a0533, 0x3daae5c5fae685864f33e9f, 0x2a50c6bd1cab8f58160a35d, 0x2f5a53105c18793673a86f3, 0x1bbf22c987add34c65efcfd, 0xfb52c11cd597bdbbcb5933, 0x75daa861d60b5ab8758cf, 0x1eaa1324cd99788765653bb, 0x1ef890b61e619a3bef7461e, 0xe8c1c9ec0f809fdc1886ed, 0x2945cf13b0eb65d05a45a7d, 0x1, 0x400, 0x100000, 0x40000000, 0x10000000000, 0x4000000000000, 0x1000000000000000, 0x400000000000000000, 0x100000000000000000000] : Array Nat)[i.val]! >>> (10*j.val)) % 1024 : Nat)
def BandW11Norm1858Ix : Fin 24 ⊕ Fin 9 ≃ Fin 33 := finSumFinEquiv
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW11Norm1858Pivot : ∀ i j : Fin 24, (BandW11Norm1858R i (BandW11Norm1858Ix (.inl j)) : ZMod 1009) =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW11Norm1858Free : ∀ (i : Fin 24) (j : Fin 9), (BandW11Norm1858R i (BandW11Norm1858Ix (.inr j)) : ZMod 1009) =
    -BandW11Norm1858Kernel (BandW11Norm1858Ix (.inl i)) j := by
  decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem BandW11Norm1858FreeRows : ∀ i j : Fin 9, BandW11Norm1858Kernel (BandW11Norm1858Ix (.inr i)) j =
    (if i=j then 1 else 0 : ZMod 1009) := by
  decide +kernel

#print axioms BandW11Norm1858Pivot
#print axioms BandW11Norm1858Free
#print axioms BandW11Norm1858FreeRows
end RectangularH3.LowDeficit.BAND
