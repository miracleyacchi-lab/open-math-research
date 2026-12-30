import QRFixedKey09MediumInverseRawV1_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey09
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem medCR : ∀i:Fin 28, PCrow i=spreadDigits 1024 1073741824 28 (CRow i) := by decide +kernel
theorem medQR : ∀i:Fin 28, PQrow i=spreadDigits 131072 1073741824 28 (QRow i) := by decide +kernel
theorem medTest : ∀i:Fin 28, packedRowDot 1024 28 (ARow i) PCrow=1009*PQrow i+1073741824^i.val := by decide +kernel
theorem medInv : natZMatrix 1009 Mmed*natZMatrix 1009 Imed=1 :=
  compact_fixed_inverse_rows (p:=1009) 1073741824 1024 1024 131072 ARow CRow QRow PCrow PQrow
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) medCR medQR medTest
#print axioms medInv
end
end RectangularH3.FAOriginalQR2039.FixedKey09
