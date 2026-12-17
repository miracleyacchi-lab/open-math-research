import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch013 : List Cert := [⟨14,113,1263⟩,
  ⟨14,114,3483⟩,
  ⟨14,115,8720⟩,
  ⟨14,116,1197⟩,
  ⟨14,117,6622⟩,
  ⟨14,118,3063⟩,
  ⟨14,119,9779⟩,
  ⟨14,120,2322⟩,
  ⟨14,121,4591⟩,
  ⟨14,122,2160⟩,
  ⟨14,123,8842⟩,
  ⟨14,124,10845⟩,
  ⟨14,125,12538⟩,
  ⟨14,126,12900⟩,
  ⟨14,127,1071⟩,
  ⟨14,128,5823⟩,
  ⟨14,129,8192⟩,
  ⟨14,130,1161⟩,
  ⟨14,131,2510⟩,
  ⟨14,132,2487⟩,
  ⟨14,133,9776⟩,
  ⟨14,134,12918⟩,
  ⟨14,135,5355⟩,
  ⟨14,136,2709⟩,
  ⟨14,137,1163⟩,
  ⟨14,138,3225⟩,
  ⟨14,139,12490⟩,
  ⟨14,140,10614⟩,
  ⟨14,141,9779⟩,
  ⟨14,142,5805⟩,
  ⟨14,143,7167⟩,
  ⟨14,144,9⟩]
theorem batch013_checked : batch013.all check = true := by decide
#print axioms batch013_checked
end RectangularH3.ThirdGap.Pointwise
