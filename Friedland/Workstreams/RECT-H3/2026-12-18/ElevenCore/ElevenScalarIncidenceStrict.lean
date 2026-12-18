import ElevenScalarIncidenceExpansion
import ElevenPolynomialCalculus

namespace RectangularH3.ElevenCore

/-- The scalar incidence coordinates are cubic in the system and
the two factors. Use the already implemented product rule directly. -/
theorem scalar_incidence_coordinate_strict
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (q : U)
    (a : (Fin 9 × Fin 6) → U → ℂ)
    (x : Fin 9 → U → ℂ) (y : Fin 6 → U → ℂ)
    (A : (Fin 9 × Fin 6) → U →L[ℂ] ℂ)
    (X : Fin 9 → U →L[ℂ] ℂ) (Y : Fin 6 → U →L[ℂ] ℂ)
    (ha : ∀ p, HasStrictFDerivAt (a p) (A p) q)
    (hx : ∀ i, HasStrictFDerivAt (x i) (X i) q)
    (hy : ∀ j, HasStrictFDerivAt (y j) (Y j) q) :
    HasStrictFDerivAt
      (fun w => ∑ p : Fin 9 × Fin 6, a p w * x p.1 w * y p.2 w)
      (∑ p : Fin 9 × Fin 6,
        (a p q * x p.1 q) • Y p.2 +
        y p.2 q • (a p q • X p.1 + x p.1 q • A p)) q := by
  classical
  apply HasStrictFDerivAt.sum
  intro p _
  exact strict_triple_product (a p) (x p.1) (y p.2)
    (A p) (X p.1) (Y p.2) q (ha p) (hx p.1) (hy p.2)

end RectangularH3.ElevenCore
