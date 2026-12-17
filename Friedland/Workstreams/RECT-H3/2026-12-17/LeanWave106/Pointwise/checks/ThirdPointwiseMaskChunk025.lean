import ThirdPointwiseMaskChecker102

namespace RectangularH3.ThirdGap.Pointwise
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def batch025 : List Cert := [⟨16,112,51495⟩,
  ⟨16,114,18733⟩,
  ⟨16,116,4859⟩,
  ⟨16,118,57648⟩,
  ⟨16,120,35109⟩,
  ⟨16,121,63422⟩,
  ⟨16,122,28086⟩,
  ⟨16,123,35951⟩,
  ⟨16,124,4715⟩,
  ⟨16,125,25567⟩,
  ⟨16,126,12312⟩,
  ⟨16,127,2644⟩,
  ⟨16,128,37485⟩,
  ⟨16,129,29630⟩,
  ⟨16,130,42422⟩,
  ⟨16,131,35939⟩,
  ⟨16,132,56172⟩,
  ⟨16,133,58871⟩,
  ⟨16,134,11414⟩,
  ⟨16,135,1588⟩,
  ⟨16,136,37449⟩,
  ⟨16,137,13214⟩,
  ⟨16,138,42134⟩,
  ⟨16,139,35936⟩,
  ⟨16,140,52044⟩,
  ⟨16,141,60854⟩,
  ⟨16,142,53223⟩,
  ⟨16,143,1061⟩,
  ⟨16,144,23404⟩,
  ⟨16,145,926⟩,
  ⟨16,146,9362⟩,
  ⟨16,147,2144⟩]
theorem batch025_checked : batch025.all check = true := by decide
#print axioms batch025_checked
end RectangularH3.ThirdGap.Pointwise
