import ResearchVerification.Friedland.SquareH2.OddLiteral99Rank

namespace ResearchVerification.Friedland.SquareH2.OddLiteral99

open Matrix GroupedCollisionGlue
open scoped Nat

/-- The original bounded-square conclusion, with the exact 30 points. -/
theorem square_9 : SquareWidthAnchors.BoundedSquare 9 9 := by
  apply GenericSquareGrowth.bounded_of_spans
  change GenericSquareGrowth.Spans (Fin 9) (Fin 9) (Fin 30)
  apply GenericSquareGrowth.spans_of_matrix
    (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ)) (fun t k => (Z t k : ℂ))
  exact TransposeMinor1009.surjective _ minor rowCode.symm colAt
    (fun i j => entry_eq (rowCode.symm i) (colAt j)) checked

#print axioms square_9

end ResearchVerification.Friedland.SquareH2.OddLiteral99
