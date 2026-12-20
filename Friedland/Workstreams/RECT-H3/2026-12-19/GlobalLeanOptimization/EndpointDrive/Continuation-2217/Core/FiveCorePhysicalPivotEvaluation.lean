import FiveCorePhysicalPivotChart

namespace RectangularH3.FiveCorePoles
open Matrix

/-- One polynomial formula for the literal quotient frame can be
specialized at every witness without choosing a new quotient basis. -/
theorem physicalPivotCols_map
    {R S I J : Type*} [CommRing R] [CommRing S]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : R →+* S) (B : Matrix I I R) (C : Matrix I J R) :
    (physicalPivotCols B C).map f = physicalPivotCols (B.map f) (C.map f) := by
  ext i j
  cases i with
  | inl i =>
    change f (-((B.adjugate * C) i j)) =
      -((((B.map f).adjugate) * C.map f) i j)
    rw [map_neg]
    have hp : (B.adjugate * C).map f = B.adjugate.map f * C.map f := Matrix.map_mul
    have ha : B.adjugate.map f = (B.map f).adjugate := f.map_adjugate B
    rw [ha] at hp
    exact congrArg Neg.neg (congrFun (congrFun hp i) j)
  | inr i =>
    by_cases hij : i = j
    · subst j
      simpa [physicalPivotCols] using f.map_det B
    · simp [physicalPivotCols, Matrix.one_apply, hij]

#print axioms physicalPivotCols_map
end RectangularH3.FiveCorePoles
