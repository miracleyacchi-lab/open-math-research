import BandC12Words1331
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem c12_tile7_1331 (j : Fin 4) :
    win0CRead 12 (⟨28+j.val,by omega⟩ : Fin 34) =
      (c12Words1331 ⟨28+j.val,by omega⟩ : ZMod 1009) := by
  have h : win0ArmIndex (12 : Fin 24) = Sum.inr ⟨(1 : Fin 13), by decide⟩ := rfl
  unfold win0CRead win0CSmallForm
  rw [h]
  change (∑ i : Fin 13, win0XSmall i * pairPilotN (i,1) ⟨28+j.val,by omega⟩) = _
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  fin_cases j <;> rfl
#print axioms c12_tile7_1331
end RectangularH3.LowDeficit.BAND
