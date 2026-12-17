import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch011 : List Cert := [⟨13,399,4915⟩,
  ⟨13,401,3279⟩,
  ⟨13,403,1230⟩,
  ⟨13,405,4473⟩,
  ⟨13,407,2159⟩,
  ⟨13,409,4234⟩,
  ⟨13,411,6554⟩,
  ⟨13,413,1973⟩,
  ⟨13,415,4137⟩,
  ⟨13,417,4574⟩,
  ⟨13,419,881⟩,
  ⟨13,421,3823⟩,
  ⟨13,423,1230⟩,
  ⟨13,425,4912⟩,
  ⟨13,427,3758⟩,
  ⟨13,429,79⟩,
  ⟨13,431,4440⟩,
  ⟨13,433,7003⟩,
  ⟨13,435,283⟩,
  ⟨13,437,2202⟩,
  ⟨13,439,5556⟩,
  ⟨13,441,3511⟩,
  ⟨13,443,1230⟩,
  ⟨13,445,4433⟩,
  ⟨13,447,3551⟩,
  ⟨13,449,78⟩,
  ⟨13,451,4368⟩,
  ⟨13,453,7582⟩,
  ⟨13,455,823⟩,
  ⟨13,457,601⟩,
  ⟨13,459,6490⟩,
  ⟨13,461,1909⟩]
theorem batch011_checked : batch011.all check = true := by decide
#print axioms batch011_checked
end RectangularH3.ThirdGap.Pointwise
