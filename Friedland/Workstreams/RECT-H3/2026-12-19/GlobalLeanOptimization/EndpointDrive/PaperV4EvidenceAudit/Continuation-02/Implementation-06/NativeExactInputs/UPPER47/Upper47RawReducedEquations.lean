import Upper47RawProductMatrices

open scoped BigOperators
open MvPolynomial
namespace RectangularH3.External.Upper47

noncomputable section
variable {G : Type*} (L : MarkedLayout G) (g h : G)
variable {I H : Type*}

abbrev SourceLabels := Fin (L.unmarked g)

/-- Four original MARKED_FAN row types, with marked target first-arm rows
indexed only by nonmarked first-axis positions. -/
inductive ReducedRow
  | unmarkedSecond : SourceLabels L g → Fin (L.width h) → ReducedRow
  | unmarkedFirst : (g = h) → SourceLabels L g → Fin L.a → ReducedRow
  | domainSecond : Cell L g → Fin L.a → Fin (L.width h) → ReducedRow
  | domainFirst : Cell L g → Fin (L.width h) → Fin L.a → ReducedRow

/-- Each column is a private nullspace direction paired with a target
annihilator direction, both supplied as cleared polynomial columns. -/
def rawReducedEntry
    (J : Matrix (SourceLabels L g) I (MvPolynomial (PairVar L g h) ℤ))
    (F : Matrix (Cell L h) H (MvPolynomial (PairVar L g h) ℤ))
    (r : ReducedRow L g h) (c : I × H) : MvPolynomial (PairVar L g h) ℤ :=
  let coeff := fun u : Cell L g =>
    ∑ l, J l c.1 * rawProduct L g h (srcVar L g h) l u
  match r with
  | .unmarkedSecond l j =>
      J l c.1 * ∑ i, X (srcVar L g h (l, Sum.inl i)) * F (i,j) c.2
  | .unmarkedFirst e l i =>
      J l c.1 * ∑ j : Fin (L.width h),
      X (srcVar L g h (l, Sum.inr (cast (congrArg (fun w => Fin (L.width w)) e.symm) j))) *
        F (i,j) c.2
  | .domainSecond u v j => coeff u * F (v,j) c.2
  | .domainFirst u j i => coeff u * F (i,j) c.2

variable {K : Type*} [CommRing K]

/-- Actual receiver second-arm equation over both the finite witness field
and characteristic zero. -/
theorem read_reduced_unmarked_second
    (J : Matrix (SourceLabels L g) I (MvPolynomial (PairVar L g h) ℤ))
    (F : Matrix (Cell L h) H (MvPolynomial (PairVar L g h) ℤ))
    (x : PairVar L g h → K) (l : SourceLabels L g) (j : Fin (L.width h)) (c : I × H) :
    let f := eval₂Hom (Int.castRingHom K) x
    f (rawReducedEntry L g h J F (.unmarkedSecond l j) c) =
      f (J l c.1) * ∑ i, x (srcVar L g h (l, Sum.inl i)) * f (F (i,j) c.2) := by
  simp [rawReducedEntry]

/-- Actual owned-arm equation contracts the private kernel against the raw
product value at its domain cell. -/
theorem read_reduced_domain_second
    (J : Matrix (SourceLabels L g) I (MvPolynomial (PairVar L g h) ℤ))
    (F : Matrix (Cell L h) H (MvPolynomial (PairVar L g h) ℤ))
    (x : PairVar L g h → K) (u : Cell L g) (v : Fin L.a) (j : Fin (L.width h)) (c : I × H) :
    let f := eval₂Hom (Int.castRingHom K) x
    f (rawReducedEntry L g h J F (.domainSecond u v j) c) =
      (∑ l, f (J l c.1) * (x (srcVar L g h (l, Sum.inl u.1)) *
        x (srcVar L g h (l, Sum.inr u.2)))) * f (F (v,j) c.2) := by
  simp [rawReducedEntry, rawProduct]

end
end RectangularH3.External.Upper47

#print axioms RectangularH3.External.Upper47.read_reduced_unmarked_second
#print axioms RectangularH3.External.Upper47.read_reduced_domain_second
