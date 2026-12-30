import QRFixedKey03OriginalPhysicalBaseV4_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey03
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
theorem coverB : ∀ d:QRLD2039 p,(∃u,pb u=d)∨∃j,fb j=d := by decide +kernel
theorem annB : F*((qrIntegerB factors).map (Int.castRingHom K)).transpose=0 := by decide +kernel
theorem idB : ∀ i j:Fin 14,F i (fb j)=if i=j then 1 else 0 := by decide +kernel
theorem pivB : ((qrIntegerB factors).map (Int.castRingHom K)).transpose.submatrix pb id*(show Matrix (QRLP2039 p) (QRLP2039 p) K from invB)=1 := by decide +kernel
#print axioms coverB
#print axioms annB
#print axioms idB
#print axioms pivB
end
end RectangularH3.FAOriginalQR2039.FixedKey03
