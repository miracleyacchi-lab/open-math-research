import FBCertPair04Rows
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBCertPair04
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
def PVPCData : Array Nat := #[
  0x10000000001000000000100000000010000000001,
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
def PVPC (i : Fin 20) : Nat := PVPCData[i.val]!
def PVPDData : Array Nat := #[
  0x970000000097000000009700000000970000000097
]
def PVPD (i : Fin 1) : Nat := PVPDData[i.val]!
def JVData : Array Nat := #[
  0x9725c9725c97
]
def JV (i : Fin 1) (j : Fin 5) : Nat := radixDigit 1024 (JVData[i.val]!) j
theorem PVright : ∀ (i : Fin 20) (j : Fin 5), radixDigit 1099511627776 (PVPC i) j = VNat i j := by decide +kernel
theorem PVcapA : ∀ (i : Fin 1) (j : Fin 20), J i j ≤ 1023 := by decide +kernel
theorem PVcapC : ∀ (i : Fin 20) (j : Fin 5), VNat i j ≤ 1046529 := by decide +kernel
theorem PVcapPC : ∀ (i : Fin 20), PVPC i < 1099511627776^5 := by decide +kernel
theorem PVcapPD : ∀ (i : Fin 1), PVPD i < 1099511627776^5 := by decide +kernel
theorem PVtest : ∀ (i : Fin 1), (∑ u : Fin 20, J i u * PVPC u)=PVPD i := by decide +kernel
theorem PVout : ∀ (i : Fin 1) (j : Fin 5), radixDigit 1099511627776 (PVPD i) j%1009=JV i j := by decide +kernel
theorem PVprod : ∀ (i : Fin 1) (j : Fin 5), (∑ u : Fin 20, J i u*VNat u j)%1009=JV i j :=
  packed_physical_product (p:=1009) 1099511627776 1023 1046529 J VNat JV PVPC PVPD
    (by decide +kernel) (by decide +kernel) PVcapA PVcapC PVright
    PVcapPC PVcapPD PVtest PVout
end RectangularH3.FBOriginalV24.FBCertPair04
