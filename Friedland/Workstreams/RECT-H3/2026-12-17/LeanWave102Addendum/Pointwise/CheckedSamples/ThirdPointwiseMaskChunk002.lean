import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch002 : List Cert := [⟨9,213,78⟩,
  ⟨9,215,37⟩,
  ⟨9,217,239⟩,
  ⟨9,219,278⟩,
  ⟨9,221,273⟩,
  ⟨10,88,285⟩,
  ⟨10,90,74⟩,
  ⟨10,92,731⟩,
  ⟨10,94,806⟩,
  ⟨10,95,561⟩,
  ⟨10,96,813⟩,
  ⟨10,97,858⟩,
  ⟨10,98,398⟩,
  ⟨10,99,132⟩,
  ⟨10,100,659⟩,
  ⟨10,101,462⟩,
  ⟨10,102,662⟩,
  ⟨10,103,561⟩,
  ⟨10,104,876⟩,
  ⟨10,105,495⟩,
  ⟨10,106,146⟩,
  ⟨10,107,538⟩,
  ⟨10,108,113⟩,
  ⟨10,109,462⟩,
  ⟨10,110,602⟩,
  ⟨10,111,561⟩,
  ⟨10,112,621⟩,
  ⟨10,113,462⟩,
  ⟨10,114,950⟩,
  ⟨10,115,534⟩,
  ⟨10,116,75⟩,
  ⟨10,117,462⟩]
theorem batch002_checked : batch002.all check = true := by decide
#print axioms batch002_checked
end RectangularH3.ThirdGap.Pointwise
