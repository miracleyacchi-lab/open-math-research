import ResearchVerification.Friedland.SquareH2.OddLiteral11_11Rank

namespace ResearchVerification.Friedland.SquareH2.OddLiteral11_11

open Matrix GroupedCollisionGlue
open scoped Nat

theorem square_11 : SquareWidthAnchors.BoundedSquare 11 11 := by
  apply GenericSquareGrowth.bounded_of_spans
  change GenericSquareGrowth.Spans (Fin 11) (Fin 11) (Fin 43)
  apply GenericSquareGrowth.spans_of_matrix
    (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ)) (fun t k => (Z t k : ℂ))
  exact TransposeMinor1009.surjective _ minor rowAt colAt
    (fun i j => entry_eq (rowAt i) (colAt j)) checked

#print axioms square_11

end ResearchVerification.Friedland.SquareH2.OddLiteral11_11
