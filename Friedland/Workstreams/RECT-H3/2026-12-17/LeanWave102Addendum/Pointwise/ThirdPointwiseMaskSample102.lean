import ThirdPointwiseMaskChecker102
namespace RectangularH3.ThirdGap.Pointwise
def sample : List Cert := [⟨9,85,171⟩,⟨9,87,443⟩,⟨9,89,62⟩,⟨9,91,49⟩,⟨9,93,239⟩,⟨9,95,278⟩,⟨9,97,32⟩,⟨9,99,110⟩]
theorem sample_checked : sample.all check = true := by decide
#print axioms sample_checked
end RectangularH3.ThirdGap.Pointwise
