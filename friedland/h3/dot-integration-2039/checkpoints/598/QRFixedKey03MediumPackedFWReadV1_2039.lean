import QRFixedKey03MediumPackedProductV1_2039
import QRFixedKey03MediumPackedPhysicalWV1_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey03
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
def FW : Matrix (Fin 14) (Fin 42) K := natRectMatrix 1009 FWmed
theorem FmedRead:∀(i:Fin 14)(j:Fin 39),(Fmed i j:K)=F i j := by
  intro i
  fin_cases i <;> decide +kernel
theorem wmedCast (h:Fin 42)(j:Fin 39):
    (qrIntegerW factors (pick h) j:K)=(Wmed j h:K) := by
  simpa using congrArg (fun z:ℤ=>(z:K)) (WphysRead h j).symm
theorem FWRead (i:Fin 14)(h:Fin 42): F.mulVec (fun j=>(qrIntegerW factors (pick h) j:K)) i=FW i h:=by
  change (∑j:Fin 39, F i j*(qrIntegerW factors (pick h) j:K))=(FWmed i h:K)
  simp only [wmedCast,←FmedRead]
  exact (projected_nat_value Wmed (Fmed i) (FWmed i) (fun h=>(FWprod i h).symm) h).symm
#print axioms FWRead
end
end RectangularH3.FAOriginalQR2039.FixedKey03
