import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch017 : List Cert := [⟨14,241,8753⟩,
  ⟨14,242,12909⟩,
  ⟨14,243,15326⟩,
  ⟨14,244,13029⟩,
  ⟨14,245,543⟩,
  ⟨14,246,2331⟩,
  ⟨14,247,2324⟩,
  ⟨14,248,14448⟩,
  ⟨14,249,10922⟩,
  ⟨14,250,11997⟩,
  ⟨14,251,4859⟩,
  ⟨14,252,5676⟩,
  ⟨14,253,1263⟩,
  ⟨14,254,3483⟩,
  ⟨14,255,8720⟩,
  ⟨14,256,1197⟩,
  ⟨14,257,6622⟩,
  ⟨14,258,3063⟩,
  ⟨14,259,9779⟩,
  ⟨14,260,2322⟩,
  ⟨14,261,4591⟩,
  ⟨14,262,2160⟩,
  ⟨14,263,8842⟩,
  ⟨14,264,10845⟩,
  ⟨14,265,12538⟩,
  ⟨14,266,12900⟩,
  ⟨14,267,1071⟩,
  ⟨14,268,5823⟩,
  ⟨14,269,8192⟩,
  ⟨14,270,1161⟩,
  ⟨15,105,16912⟩,
  ⟨15,107,27482⟩]
theorem batch017_checked : batch017.all check = true := by decide
#print axioms batch017_checked
end RectangularH3.ThirdGap.Pointwise
