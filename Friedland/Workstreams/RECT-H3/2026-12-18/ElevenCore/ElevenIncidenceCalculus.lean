import ElevenPolynomialCalculus

namespace RectangularH3.ElevenCore

open scoped BigOperators

/-- Coordinate form of F(a ⊗ b), allowing all three factors to vary. -/
theorem incidence_coordinate_strict
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {J K : Type*} [Fintype J] [Fintype K]
    (f : J → K → U → ℂ) (a : J → U → ℂ) (b : K → U → ℂ)
    (F : J → K → U →L[ℂ] ℂ)
    (A : J → U →L[ℂ] ℂ) (B : K → U →L[ℂ] ℂ) (x : U)
    (hf : ∀ j k, HasStrictFDerivAt (f j k) (F j k) x)
    (ha : ∀ j, HasStrictFDerivAt (a j) (A j) x)
    (hb : ∀ k, HasStrictFDerivAt (b k) (B k) x) :
    HasStrictFDerivAt (fun y => ∑ j, ∑ k, f j k y * a j y * b k y)
      (∑ j, ∑ k, (f j k x * a j x) • B k +
        b k x • (f j k x • A j + a j x • F j k)) x := by
  classical
  apply HasStrictFDerivAt.sum
  intro j _
  apply HasStrictFDerivAt.sum
  intro k _
  exact strict_triple_product (f j k) (a j) (b k)
    (F j k) (A j) (B k) x (hf j k) (ha j) (hb k)

/-- Specialization to actual continuous linear coordinate projections. -/
theorem incidence_linear_coordinates_strict
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {J K : Type*} [Fintype J] [Fintype K]
    (f : J → K → U →L[ℂ] ℂ)
    (a : J → U →L[ℂ] ℂ) (b : K → U →L[ℂ] ℂ) (x : U) :
    HasStrictFDerivAt (fun y => ∑ j, ∑ k, f j k y * a j y * b k y)
      (∑ j, ∑ k, (f j k x * a j x) • b k +
        b k x • (f j k x • a j + a j x • f j k)) x := by
  exact incidence_coordinate_strict _ _ _ f a b x
    (fun j k => (f j k).hasStrictFDerivAt)
    (fun j => (a j).hasStrictFDerivAt)
    (fun k => (b k).hasStrictFDerivAt)

#print axioms incidence_linear_coordinates_strict

end RectangularH3.ElevenCore
