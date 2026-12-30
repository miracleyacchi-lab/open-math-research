import QRFixedKey15OriginalPackedJFV1_2039
import QRFixedKey15PhysicalVReadV3_2039
import QRFixedKey15PhysicalWReadV3_2039
import QRFixedKey15PackedOuterRowsV1_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey15
open Matrix RectangularH3.FBOriginalV24 RectangularH3.FAOriginalQR2039.FixedKey15Packed
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem vCast (h:Fin 112) (j:Fin 24):
    (qrIntegerV factors (pick h) j:K)=(Vnat j h:K) := by
  simpa using congrArg (fun z:ℤ=>(z:K)) (physicalVRead h j).symm
theorem wCast (h:Fin 112) (j:Fin 39):
    (qrIntegerW factors (pick h) j:K)=(Wnat j h:K) := by
  simpa using congrArg (fun z:ℤ=>(z:K)) (physicalWRead h j).symm
theorem JVactual (h:Fin 112) (u:Fin 8) :
    (JVnat u h:K)=J.mulVec (fun j=>(qrIntegerV factors (pick h) j:K)) u := by
  change (JVnat u h:K)=∑ j:Fin 24,(Jnat u j:K)*(qrIntegerV factors (pick h) j:K)
  simp only [vCast]
  exact projected_nat_value Vnat (Jnat u) (JVnat u) (fun h=>(JVPackprod u h).symm) h
theorem FWactual (h:Fin 112) (u:Fin 14) :
    (FWnat u h:K)=F.mulVec (fun j=>(qrIntegerW factors (pick h) j:K)) u := by
  change (FWnat u h:K)=∑ j:Fin 39,(Fnat u j:K)*(qrIntegerW factors (pick h) j:K)
  simp only [wCast]
  exact projected_nat_value Wnat (Fnat u) (FWnat u) (fun h=>(FWPackprod u h).symm) h
theorem entries (i j:Fin 112):
    natZMatrix 1009 Mnat i j=J.mulVec (fun n=>(qrIntegerV factors (pick i) n:K)) (flatEquiv.symm j).1*
    F.mulVec (fun n=>(qrIntegerW factors (pick i) n:K)) (flatEquiv.symm j).2 := by
  change (Mnat i j:K)=_
  rw [←JVactual,←FWactual]
  have e:=congrArg (fun t:Nat=>(t:K)) (entryNatPacked i j)
  simpa using e.symm
#print axioms vCast
#print axioms wCast
#print axioms JVactual
#print axioms FWactual
#print axioms entries
end
end RectangularH3.FAOriginalQR2039.FixedKey15
