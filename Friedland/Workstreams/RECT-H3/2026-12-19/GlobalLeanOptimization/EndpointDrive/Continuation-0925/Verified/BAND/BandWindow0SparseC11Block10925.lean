import BandWindow0PhysicalSparseTailCore0916
namespace RectangularH3.LowDeficit.BAND
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem band_C11_block1_0925 (j : Fin 10) :
    win0CRead 11 (⟨11+j.val,by have := j.isLt; omega⟩ : Fin 34) =
      win0CArchived 11 (⟨11+j.val,by have := j.isLt; omega⟩ : Fin 34) := by
  unfold win0CRead
  change win0CSmallForm win0XSmall win0YSmall pairPilotN
    (⟨10+(1:Fin 2).val, by decide⟩ : Fin 24) _ = _
  rw [band_pureC_tail_arm_interval]
  fin_cases j <;> rfl

#print axioms band_C11_block1_0925
end RectangularH3.LowDeficit.BAND
