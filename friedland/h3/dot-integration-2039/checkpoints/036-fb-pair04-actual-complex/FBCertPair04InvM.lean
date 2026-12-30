import FBCertPair04ProjW
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBCertPair04
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
def IMAData : Array Nat := #[
  0x355bd604488d8,
  0x7975f9f756d2,
  0xdc4a0853d480,
  0x22cac0e13db5e,
  0x215552867022a
]
def IMA (i : Fin 5) (j : Fin 5) : Nat := radixDigit 1024 (IMAData[i.val]!) j
def IMPCData : Array Nat := #[
  0x2150000056c0000237000008540000262,
  0x31e00000f8c000013400000d6400003dc,
  0x1f900000d7400000ce00000cb8000016f,
  0x2e600000b2800001e30000005400001fa,
  0x20800000e94000026400000de4000013c
]
def IMPC (i : Fin 5) : Nat := IMPCData[i.val]!
def IMPDData : Array Nat := #[
  0x189a5e0082ddf401265fb005f16200133ad2,
  0x1904c90077e7ac00ff73d00653eb401733b3,
  0xa2563003201b0006e9b20023e75c008f9d7,
  0x17f0e3006aaa14013957800532398014fc23,
  0x17046800760eb4010698a0066e85c014b922
]
def IMPD (i : Fin 5) : Nat := IMPDData[i.val]!
theorem IMcapC : ∀ (i : Fin 5) (j : Fin 5), radixDigit 1073741824 (IMPC i) j ≤ 1023 := by decide +kernel
theorem IMcapPC : ∀ (i : Fin 5), IMPC i < 1073741824^5 := by decide +kernel
theorem IMcapPD : ∀ (i : Fin 5), IMPD i < 1073741824^5 := by decide +kernel
theorem IMresidue : ∀ (i : Fin 5) (j : Fin 5), radixDigit 1073741824 (IMPD i) j%1009 = (if i=j then 1 else 0) := by decide +kernel
theorem IMtest : ∀ (i : Fin 5), (∑ k : Fin 5, IMA i k * IMPC k) = IMPD i := by decide +kernel
def IMInv : Matrix (Fin 5) (Fin 5) K := natZMatrix 1009 (fun i j => radixDigit 1073741824 (IMPC i) j)
theorem IMinverse : natZMatrix 1009 IMA * IMInv = 1 :=
  radix_inverse_digits (p:=1009) 1073741824 1023 1023 IMA IMPC IMPD
    (by decide +kernel) (by decide +kernel) (fun _ _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1024)))
    IMcapC IMcapPC IMcapPD IMresidue IMtest
end RectangularH3.FBOriginalV24.FBCertPair04
