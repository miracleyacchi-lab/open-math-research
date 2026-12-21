import BandWindow0SparseCW11Four0925
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem win0_actual_CW11_col20_0925 :
    win0Physical win0K 11 (20:Fin 30) = win0A 11 20 := by
  have h (k : Fin 10) : win0WSmall (Fin.natAdd 24 k) 20 =
      if k=(0:Fin 10) then win0WSmall (Fin.natAdd 24 k) 20 else 0 := by
    fin_cases k <;> rfl
  rw [win0_actual_CW11_four_0925 _ 0 h]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

#print axioms win0_actual_CW11_col20_0925
end RectangularH3.LowDeficit.BAND
