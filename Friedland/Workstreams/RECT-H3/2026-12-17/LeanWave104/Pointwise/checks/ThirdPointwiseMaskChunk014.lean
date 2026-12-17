import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch014 : List Cert := [⟨14,145,207⟩,
  ⟨14,146,3483⟩,
  ⟨14,147,9248⟩,
  ⟨14,148,12900⟩,
  ⟨14,149,14042⟩,
  ⟨14,150,13287⟩,
  ⟨14,151,1043⟩,
  ⟨14,152,6201⟩,
  ⟨14,153,2510⟩,
  ⟨14,154,10578⟩,
  ⟨14,155,8753⟩,
  ⟨14,156,9453⟩,
  ⟨14,157,7134⟩,
  ⟨14,158,12900⟩,
  ⟨14,159,1071⟩,
  ⟨14,160,3354⟩,
  ⟨14,161,8193⟩,
  ⟨14,162,612⟩,
  ⟨14,163,8922⟩,
  ⟨14,164,12771⟩,
  ⟨14,165,13173⟩,
  ⟨14,166,6192⟩,
  ⟨14,167,3871⟩,
  ⟨14,168,2451⟩,
  ⟨14,169,8720⟩,
  ⟨14,170,9417⟩,
  ⟨14,171,14798⟩,
  ⟨14,172,2934⟩,
  ⟨14,173,9779⟩,
  ⟨14,174,13950⟩,
  ⟨14,175,7134⟩,
  ⟨14,176,36⟩]
theorem batch014_checked : batch014.all check = true := by decide
#print axioms batch014_checked
end RectangularH3.ThirdGap.Pointwise
