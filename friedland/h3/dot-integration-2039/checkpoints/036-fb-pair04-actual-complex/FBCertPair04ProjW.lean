import FBCertPair04ProjV
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBCertPair04
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
def PWPCData : Array Nat := #[
  0x1fa,
  0x1fa0000000000,
  0x1fa00000000000000000000,
  0x1fa000000000000000000000000000000,
  0x1fa0000000000000000000000000000000000000000,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0
]
def PWPC (i : Fin 25) : Nat := PWPCData[i.val]!
def PWPDData : Array Nat := #[
  0x17f7400000229700000046c92000006d14e0000002982,
  0x3cc78000000d578000001972c0000037d680000067e4a,
  0x1ffee0000012488000000a40e0000078332000006e11e,
  0x79ce400000161ce000001f412000001fa00000003b4c0,
  0x1ce84000007c666000004ed0c000001ee240000012e6a
]
def PWPD (i : Fin 5) : Nat := PWPDData[i.val]!
def FWData : Array Nat := #[
  0x12369163cd218,
  0x2e228935a9af5,
  0x37d37a75eef40,
  0x1d6c1774602d0,
  0x15ffbbbd5dede
]
def FW (i : Fin 5) (j : Fin 5) : Nat := radixDigit 1024 (FWData[i.val]!) j
theorem PWright : ∀ (i : Fin 25) (j : Fin 5), radixDigit 1099511627776 (PWPC i) j = WNat i j := by decide +kernel
theorem PWcapA : ∀ (i : Fin 5) (j : Fin 25), F i j ≤ 1023 := by decide +kernel
theorem PWcapC : ∀ (i : Fin 25) (j : Fin 5), WNat i j ≤ 1023 := by decide +kernel
theorem PWcapPC : ∀ (i : Fin 25), PWPC i < 1099511627776^5 := by decide +kernel
theorem PWcapPD : ∀ (i : Fin 5), PWPD i < 1099511627776^5 := by decide +kernel
theorem PWtest : ∀ (i : Fin 5), (∑ u : Fin 25, F i u * PWPC u)=PWPD i := by decide +kernel
theorem PWout : ∀ (i : Fin 5) (j : Fin 5), radixDigit 1099511627776 (PWPD i) j%1009=FW i j := by decide +kernel
theorem PWprod : ∀ (i : Fin 5) (j : Fin 5), (∑ u : Fin 25, F i u*WNat u j)%1009=FW i j :=
  packed_physical_product (p:=1009) 1099511627776 1023 1023 F WNat FW PWPC PWPD
    (by decide +kernel) (by decide +kernel) PWcapA PWcapC PWright
    PWcapPC PWcapPD PWtest PWout
end RectangularH3.FBOriginalV24.FBCertPair04
