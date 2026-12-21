import LinkedStencil1920
namespace RectangularH3.D8Representative
open Gale
open scoped BigOperators

theorem eval_selected_row2123 (v : LinkedIndex1920 → ℂ) (t : Fin 8) :
    (∑ j, (linkedL1920 t j : ℂ) * v j) =
      v (.inl ()) + ∑ j : Fin 6 ⊕ Unit, v (.inr (t,j)) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [linkedL1920, Int.cast_one, one_mul]
  have hc (i : Fin 8) :
      (∑ j : Fin 6 ⊕ Unit, ((if i=t then 1 else 0 : ℤ) : ℂ) * v (.inr (i,j))) =
        if i=t then ∑ j : Fin 6 ⊕ Unit, v (.inr (i,j)) else 0 := by
    by_cases hi : i=t <;> simp [hi]
  simp_rw [hc]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

#print axioms eval_selected_row2123
end RectangularH3.D8Representative
