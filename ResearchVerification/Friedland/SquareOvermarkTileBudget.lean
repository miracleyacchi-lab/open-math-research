import Mathlib

namespace ResearchVerification.Friedland

/-- Tile coranks before external evaluations: diagonal and ordered cross pieces. -/
theorem squareOvermarkTwoBlockBudget (b c t v : ℤ) :
    (3*b*b-t*(2*b+1)) + (3*c*c-v*(2*c+1)) +
      2*(3*b*c-t*c-v*b) =
      3*(b+c)*(b+c)-(t+v)*(2*(b+c)+1) := by
  ring

/-- A cross tile incident with a block of triple-multiple width and mark count
    has corank divisible by three. -/
theorem squareOvermarkCrossMultiple (b t c v : ℤ) :
    3*(3*b*c)-(3*t)*c-v*(3*b) = 3*(3*b*c-t*c-v*b) := by
  ring

#print axioms squareOvermarkTwoBlockBudget
#print axioms squareOvermarkCrossMultiple

end ResearchVerification.Friedland
