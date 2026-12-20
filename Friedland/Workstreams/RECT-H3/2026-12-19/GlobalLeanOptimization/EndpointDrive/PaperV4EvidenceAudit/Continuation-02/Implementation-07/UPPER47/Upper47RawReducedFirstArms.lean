import Upper47RawReducedEquations

open scoped BigOperators
open MvPolynomial
namespace RectangularH3.External.Upper47

noncomputable section
variable {G : Type*} (L : MarkedLayout G) (g h : G)
variable {I H K : Type*} [CommRing K]

/-- The first-arm block in a self receiver uses the very same source
coordinate variables; no identification of separately specialized x/y is needed. -/
theorem read_reduced_unmarked_first_self
    (J : Matrix (SourceLabels L g) I (MvPolynomial (PairVar L g g) ℤ))
    (F : Matrix (Cell L g) H (MvPolynomial (PairVar L g g) ℤ))
    (x : PairVar L g g → K) (l : SourceLabels L g) (i : Fin L.a) (c : I × H) :
    let f := eval₂Hom (Int.castRingHom K) x
    f (rawReducedEntry L g g J F (.unmarkedFirst rfl l i) c) =
      f (J l c.1) * ∑ j : Fin (L.width g),
        x (srcVar L g g (l, Sum.inr j)) * f (F (i,j) c.2) := by
  simp [rawReducedEntry]

/-- This is the marked target first-arm equation at each selected label;
the literal roster restricts its index to the nonmarked first axes. -/
theorem read_reduced_domain_first
    (J : Matrix (SourceLabels L g) I (MvPolynomial (PairVar L g h) ℤ))
    (F : Matrix (Cell L h) H (MvPolynomial (PairVar L g h) ℤ))
    (x : PairVar L g h → K) (u : Cell L g) (j : Fin (L.width h)) (i : Fin L.a) (c : I × H) :
    let f := eval₂Hom (Int.castRingHom K) x
    f (rawReducedEntry L g h J F (.domainFirst u j i) c) =
      (∑ l, f (J l c.1) * (x (srcVar L g h (l, Sum.inl u.1)) *
        x (srcVar L g h (l, Sum.inr u.2)))) * f (F (i,j) c.2) := by
  simp [rawReducedEntry, rawProduct]

end
end RectangularH3.External.Upper47

#print axioms RectangularH3.External.Upper47.read_reduced_unmarked_first_self
#print axioms RectangularH3.External.Upper47.read_reduced_domain_first
