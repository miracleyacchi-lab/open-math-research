import HigherActualEdgeAffineTableRelink1300

namespace RectangularH3.LowDeficit
open MvPolynomial

/-- The one-edge polynomial map consumed by the common open reads exactly
the destination minus the source from the same block table. -/
theorem higher_actual_edge_literal_readback
    {G V I : Type*} (src dst : G → V) (offset : V → Matrix I I ℂ)
    (z : V × I × I → ℂ) (g : G) :
    (higherEdgeAffineTable src dst offset g).map (eval z) =
      (fun i j => z (dst g,i,j) + offset (dst g) i j) -
      (fun i j => z (src g,i,j) + offset (src g) i j) := by
  ext i j
  simp [higherEdgeAffineTable]

#print axioms higher_actual_edge_literal_readback
end RectangularH3.LowDeficit
