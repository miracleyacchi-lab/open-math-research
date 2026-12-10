import ResearchVerification.Friedland.SquareH2.SmallOddFinalOne
import ResearchVerification.Friedland.SquareH2.TorusAnchor13_258

/-! Exact original square H2. All paper cases are now connected
in the source script. Full Lean compilation, kernel recheck and
official acceptance have NOT yet been established. -/
namespace ResearchVerification.Friedland.SquareH2.CompleteSquareH2

theorem h2 : H2AnchorEquivalence.H2Exact :=
  SmallOddFinalOne.exact_of_torus TorusAnchor13_258.square

#print axioms h2

end ResearchVerification.Friedland.SquareH2.CompleteSquareH2
