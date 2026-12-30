import QRFixedKey03OriginalPhysicalBaseV3_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey03
open Matrix RectangularH3.FBOriginalV24
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def JV:Matrix (Fin 3) (Fin 42) K := Matrix.of ![![157,157,157,583,583,583,963,963,963,860,860,860,112,112,112,186,186,186,757,757,757,973,973,973,1,1,1,0,0,0,0,0,0,899,899,899,570,570,570,570,570,570],![832,832,832,989,989,989,49,49,49,189,189,189,247,247,247,847,847,847,193,193,193,157,157,157,0,0,0,1,1,1,0,0,0,427,427,427,692,692,692,692,692,692],![504,504,504,655,655,655,795,795,795,387,387,387,536,536,536,530,530,530,157,157,157,944,944,944,0,0,0,0,0,0,1,1,1,512,512,512,901,901,901,901,901,901]]
theorem JVRead : ∀ (i:Fin 3) (h:Fin 42), J.mulVec (fun t=>(qrIntegerV factors (pick h) t:K)) i=JV i h := by
  intro i
  fin_cases i <;> decide +kernel
#print axioms JVRead
end
end RectangularH3.FAOriginalQR2039.FixedKey03
