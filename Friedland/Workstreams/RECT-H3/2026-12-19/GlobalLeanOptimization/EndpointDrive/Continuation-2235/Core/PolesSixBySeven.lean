import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.FiveCorePoles
open scoped BigOperators
def sixBySeven (i : Fin 6) (j : Fin 7) : Fin 42 := finProdFinEquiv (i,j)
theorem sum_six_by_seven (f : Fin 42 → ℕ) :
    (∑ i : Fin 42, f i) = ∑ i : Fin 6, ∑ j : Fin 7, f (sixBySeven i j) := by
  rw [← (finProdFinEquiv : Fin 6 × Fin 7 ≃ Fin 42).sum_comp f]
  exact Fintype.sum_prod_type _
#print axioms sum_six_by_seven
end RectangularH3.FiveCorePoles
