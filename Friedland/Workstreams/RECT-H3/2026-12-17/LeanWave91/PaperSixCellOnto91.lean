import PaperSixActualTests91

namespace RectangularH3.Paper
open MvPolynomial Matrix Module
open scoped BigOperators Matrix
variable {K I E J : Type} [Field K] [Fintype E] [Fintype J]

noncomputable def physicalMarkedTest91 {g : Nat}
    (Z : Matrix E J (MvPolynomial I K))
    (G : Fin 6 → Matrix J (Fin g) (MvPolynomial I K))
    (x : I → K) (i : Fin 6) (j : Fin g) : Module.Dual K (E → K) :=
  (LinearMap.proj j).comp ((Z.map (aeval x) * (G i).map (aeval x))ᵀ).mulVecLin

theorem six_actual_cells_onto91 {b g : Nat}
    (Z : Matrix E J (MvPolynomial I K))
    (G : Fin 6 → Matrix J (Fin g) (MvPolynomial I K)) (x : I → K)
    (hI : ∀ i, LinearIndependent K (physicalMarkedTest91 Z G x i))
    (hD : ∀ i j, i ≠ j → Disjoint
      (Submodule.span K (Set.range (physicalMarkedTest91 Z G x i)))
      (Submodule.span K (Set.range (physicalMarkedTest91 Z G x j)))) :
    ∀ c : SixCell76 b, Function.Surjective ((sixPolynomialTests91 Z G c).map (aeval x)).mulVec := by
  intro c y
  have hh := six_cell_tests_independent76 (b₀:=b) (physicalMarkedTest91 Z G x) hI hD c
  obtain ⟨z,hz⟩ := eval_independent_duals76 _ hh y
  refine ⟨z,?_⟩
  funext p
  have h := congrFun hz p
  change ∑ e, (Z.map (aeval x) * (G p.1.val).map (aeval x)) e p.2 * z e = y p at h
  change ∑ e, ((sixPolynomialTests91 Z G c).map (aeval x)) p e * z e = y p
  simpa only [six_polynomial_tests_eval91] using h

#print axioms six_actual_cells_onto91
end RectangularH3.Paper
