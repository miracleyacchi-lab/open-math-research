import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch001 : List Cert := [⟨9,149,33⟩,
  ⟨9,151,238⟩,
  ⟨9,153,275⟩,
  ⟨9,155,206⟩,
  ⟨9,157,170⟩,
  ⟨9,159,187⟩,
  ⟨9,161,286⟩,
  ⟨9,163,33⟩,
  ⟨9,165,111⟩,
  ⟨9,167,274⟩,
  ⟨9,169,478⟩,
  ⟨9,171,62⟩,
  ⟨9,173,121⟩,
  ⟨9,175,411⟩,
  ⟨9,177,68⟩,
  ⟨9,179,234⟩,
  ⟨9,181,307⟩,
  ⟨9,183,222⟩,
  ⟨9,185,78⟩,
  ⟨9,187,49⟩,
  ⟨9,189,207⟩,
  ⟨9,191,306⟩,
  ⟨9,193,116⟩,
  ⟨9,195,117⟩,
  ⟨9,197,474⟩,
  ⟨9,199,78⟩,
  ⟨9,201,289⟩,
  ⟨9,203,239⟩,
  ⟨9,205,279⟩,
  ⟨9,207,48⟩,
  ⟨9,209,167⟩,
  ⟨9,211,341⟩]
theorem batch001_checked : batch001.all check = true := by decide
#print axioms batch001_checked
end RectangularH3.ThirdGap.Pointwise
