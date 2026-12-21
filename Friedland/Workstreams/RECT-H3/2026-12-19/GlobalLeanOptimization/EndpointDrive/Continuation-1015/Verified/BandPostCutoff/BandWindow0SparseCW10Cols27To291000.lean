import BandWindow0SparseCWCore0925
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

theorem win0_actual_CW10_cols_27_29_1000 (j : Fin 3) :
    win0Physical win0K 10 (⟨27+j.val,by have := j.isLt; omega⟩ : Fin 30) =
      win0A 10 (⟨27+j.val,by have := j.isLt; omega⟩ : Fin 30) := by
  change win0Physical win0K (⟨10+(0:Fin 2).val,by decide⟩ : Fin 24) _ = _
  rw [win0_actual_CW_tail_0925]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  fin_cases j <;> rfl

#print axioms win0_actual_CW10_cols_27_29_1000
end RectangularH3.LowDeficit.BAND
