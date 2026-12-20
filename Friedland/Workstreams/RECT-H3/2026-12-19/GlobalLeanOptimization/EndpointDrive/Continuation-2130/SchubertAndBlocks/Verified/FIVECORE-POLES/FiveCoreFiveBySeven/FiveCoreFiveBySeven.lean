import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

namespace RectangularH3.FiveCorePoles
open scoped BigOperators

def fiveBySeven (i : Fin 5) (j : Fin 7) : Fin 35 := finProdFinEquiv (i,j)

theorem sum_five_by_seven (f : Fin 35 → ℕ) :
    (∑ i : Fin 35, f i) = ∑ i : Fin 5, ∑ j : Fin 7, f (fiveBySeven i j) := by
  rw [← (finProdFinEquiv : Fin 5 × Fin 7 ≃ Fin 35).sum_comp f]
  exact Fintype.sum_prod_type _

#print axioms sum_five_by_seven
end RectangularH3.FiveCorePoles
