import ResearchVerification.Friedland.SquareH2.OddLiteral11_12Rank

namespace ResearchVerification.Friedland.SquareH2.OddLiteral11_12

open Matrix GroupedCollisionGlue
open scoped Nat

theorem square_12 : SquareWidthAnchors.BoundedSquare 11 12 := by
  apply GenericSquareGrowth.bounded_of_spans
  change GenericSquareGrowth.Spans (Fin 11) (Fin 12) (Fin 48)
  apply GenericSquareGrowth.spans_of_matrix
    (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ)) (fun t k => (Z t k : ℂ))
  exact TransposeMinor1009.surjective _ minor rowAt colAt
    (fun i j => entry_eq (rowAt i) (colAt j)) checked

#print axioms square_12

end ResearchVerification.Friedland.SquareH2.OddLiteral11_12
