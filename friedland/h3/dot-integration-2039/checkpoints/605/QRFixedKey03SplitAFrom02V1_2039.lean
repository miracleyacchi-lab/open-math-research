import QRFixedKey02GenericV2_2039
import QRFixedKey03OriginalPhysicalBaseV5_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey03
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
theorem coverA : ∀ n:QRLOsrc2039 p,(∃u,pa u=n)∨∃j,fa j=n := RectangularH3.FAOriginalQR2039.FixedKey02.cert.coverA
theorem annA : (show Matrix (Fin 3) (QRLOsrc2039 p) K from J)*(qrIntegerA factors).map (Int.castRingHom K)=0 := RectangularH3.FAOriginalQR2039.FixedKey02.cert.annA
theorem idA : ∀ i j:Fin 3,J i (fa j)=if i=j then 1 else 0 := RectangularH3.FAOriginalQR2039.FixedKey02.cert.idA
theorem pivA : ((qrIntegerA factors).map (Int.castRingHom K)).submatrix pa id*(show Matrix (QRLU2039 p) (QRLU2039 p) K from invA)=1 := RectangularH3.FAOriginalQR2039.FixedKey02.cert.pivA
#print axioms coverA
#print axioms annA
#print axioms idA
#print axioms pivA
end
end RectangularH3.FAOriginalQR2039.FixedKey03
