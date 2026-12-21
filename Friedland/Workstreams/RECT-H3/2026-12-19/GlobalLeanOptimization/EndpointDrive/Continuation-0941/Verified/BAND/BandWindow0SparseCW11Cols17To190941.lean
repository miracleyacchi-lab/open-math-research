import BandWindow0SparseCW11Four0925
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem win0_actual_CW11_cols_17_19_0941 (j : Fin 3) :
    win0Physical win0K 11 (⟨17+j.val,by have := j.isLt; omega⟩ : Fin 30) =
      win0A 11 (⟨17+j.val,by have := j.isLt; omega⟩ : Fin 30) := by
  let c : Fin 30 := ⟨17+j.val,by have := j.isLt; omega⟩
  let k0 : Fin 10 := ⟨7+j.val,by have := j.isLt; omega⟩
  have h (k : Fin 10) : win0WSmall (Fin.natAdd 24 k) c =
      if k=k0 then win0WSmall (Fin.natAdd 24 k) c else 0 := by
    dsimp [c,k0]
    fin_cases j <;> fin_cases k <;> rfl
  change win0Physical win0K 11 c = win0A 11 c
  rw [win0_actual_CW11_four_0925 _ k0 h]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  dsimp [c,k0]
  fin_cases j <;> rfl

#print axioms win0_actual_CW11_cols_17_19_0941
end RectangularH3.LowDeficit.BAND
