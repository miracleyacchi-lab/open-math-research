import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch000 : List Cert := [⟨9,85,171⟩,
  ⟨9,87,443⟩,
  ⟨9,89,62⟩,
  ⟨9,91,49⟩,
  ⟨9,93,239⟩,
  ⟨9,95,278⟩,
  ⟨9,97,32⟩,
  ⟨9,99,110⟩,
  ⟨9,101,345⟩,
  ⟨9,103,414⟩,
  ⟨9,105,69⟩,
  ⟨9,107,203⟩,
  ⟨9,109,278⟩,
  ⟨9,111,17⟩,
  ⟨9,113,47⟩,
  ⟨9,115,305⟩,
  ⟨9,117,463⟩,
  ⟨9,119,38⟩,
  ⟨9,121,101⟩,
  ⟨9,123,373⟩,
  ⟨9,125,48⟩,
  ⟨9,127,206⟩,
  ⟨9,129,305⟩,
  ⟨9,131,222⟩,
  ⟨9,133,286⟩,
  ⟨9,135,49⟩,
  ⟨9,137,151⟩,
  ⟨9,139,304⟩,
  ⟨9,141,206⟩,
  ⟨9,143,293⟩,
  ⟨9,145,255⟩,
  ⟨9,147,30⟩]
theorem batch000_checked : batch000.all check = true := by decide
#print axioms batch000_checked
end RectangularH3.ThirdGap.Pointwise
