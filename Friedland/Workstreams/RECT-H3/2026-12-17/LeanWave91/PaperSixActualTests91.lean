import PaperSixCellCosts76
import PaperActualJointFlag90
import PaperSelectPivot81

/-! The test matrix has exactly one column for each physical coordinate
of a cell. Both incident mark planes at a shared cell enter that matrix. -/
namespace RectangularH3.Paper
open MvPolynomial Matrix
open scoped BigOperators Matrix
variable {K I E J : Type} [Field K] [Fintype E] [Fintype J]

noncomputable def sixPolynomialTests91 {b g : Nat}
    (Z : Matrix E J (MvPolynomial I K))
    (G : Fin 6 → Matrix J (Fin g) (MvPolynomial I K))
    (c : SixCell76 b) : Matrix (SixPort76 g c) E (MvPolynomial I K) :=
  fun p e => (Z * G p.1.val) e p.2

omit [Fintype E] in
theorem six_polynomial_tests_eval91 {b g : Nat}
    (Z : Matrix E J (MvPolynomial I K))
    (G : Fin 6 → Matrix J (Fin g) (MvPolynomial I K))
    (x : I → K) (c : SixCell76 b) (p : SixPort76 g c) (e : E) :
    ((sixPolynomialTests91 Z G c).map (aeval x)) p e =
      (Z.map (aeval x) * (G p.1.val).map (aeval x)) e p.2 := by
  change ((Z * G p.1.val).map (aeval x)) e p.2 = _
  rw [Matrix.map_mul]

theorem six_physical_test_equations91 {b g : Nat}
    (Z : Matrix E J (MvPolynomial I K))
    (G : Fin 6 → Matrix J (Fin g) (MvPolynomial I K))
    (x : I → K) (z : SixCell76 b → E → K)
    (annihilates : ∀ (c : SixCell76 b) (p : SixPort76 g c),
      ∑ e, (Z.map (aeval x) * (G p.1.val).map (aeval x)) e p.2 * z c e = 0) :
    ∀ c, (sixPolynomialTests91 Z G c).map (aeval x) *ᵥ z c = 0 := by
  intro c
  funext p
  change ∑ e, ((sixPolynomialTests91 Z G c).map (aeval x)) p e * z c e = 0
  simp only [six_polynomial_tests_eval91]
  exact annihilates c p

theorem six_physical_test_pivots91 {b g : Nat}
    (Z : Matrix E J (MvPolynomial I K))
    (G : Fin 6 → Matrix J (Fin g) (MvPolynomial I K))
    (x : I → K)
    (onto : ∀ c : SixCell76 b, Function.Surjective
      ((sixPolynomialTests91 Z G c).map (aeval x)).mulVec) :
    ∃ pivot : ∀ c : SixCell76 b, SixPort76 g c ↪ E,
      ∀ c, (((sixPolynomialTests91 Z G c).map (aeval x)).submatrix id (pivot c)).det ≠ 0 := by
  classical
  choose e he using fun c => select_pivot81 ((sixPolynomialTests91 Z G c).map (aeval x)) (onto c)
  exact ⟨e,he⟩

#print axioms six_physical_test_equations91
#print axioms six_physical_test_pivots91
end RectangularH3.Paper
