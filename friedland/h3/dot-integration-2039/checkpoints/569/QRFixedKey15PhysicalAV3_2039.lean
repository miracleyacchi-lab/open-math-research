import QRFixedKey15OriginalPackedJFV1_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey15
open Matrix RectangularH3.FBOriginalV24 RectangularH3.FAOriginalQR2039.FixedKey15Packed
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem coverA : ∀ n:QRLOsrc2039 p,(∃u,pa u=n)∨∃j,fa j=n := by decide +kernel
theorem annA : J*(qrIntegerA factors).map (Int.castRingHom K)=0 := by decide +kernel
theorem idA : ∀ i j:Fin 8,J i (fa j)=if i=j then 1 else 0 := by decide +kernel
theorem pivA : ((qrIntegerA factors).map (Int.castRingHom K)).submatrix pa id*(show Matrix (QRLU2039 p) (QRLU2039 p) K from invA)=1 := by decide +kernel
#print axioms coverA
#print axioms annA
#print axioms idA
#print axioms pivA
end
end RectangularH3.FAOriginalQR2039.FixedKey15
