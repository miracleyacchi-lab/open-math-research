import QRFixedKey14OriginalPackedJFV2_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey14
open Matrix RectangularH3.FBOriginalV24 RectangularH3.FAOriginalQR2039.FixedKey14Packed
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem coverB : ∀ n:QRLD2039 p,(∃u,pb u=n)∨∃j,fb j=n := by decide +kernel
theorem annB : F*((qrIntegerB factors).map (Int.castRingHom K)).transpose=0 := by decide +kernel
theorem idB : ∀ i j:Fin 14,F i (fb j)=if i=j then 1 else 0 := by decide +kernel
theorem pivB : ((qrIntegerB factors).map (Int.castRingHom K)).transpose.submatrix pb id*(show Matrix (QRLP2039 p) (QRLP2039 p) K from invB)=1 := by decide +kernel
#print axioms coverB
#print axioms annB
#print axioms idB
#print axioms pivB
end
end RectangularH3.FAOriginalQR2039.FixedKey14
