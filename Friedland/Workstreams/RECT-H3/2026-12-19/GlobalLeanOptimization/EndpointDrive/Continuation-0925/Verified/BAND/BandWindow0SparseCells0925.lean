import BandWindow0PhysicalSparseTailCore0916
namespace RectangularH3.LowDeficit.BAND
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option cbv.warning false

theorem band_C11_pilot_0925 :
  win0CRead 11 (21:Fin 34) = win0CArchived 11 21 := by
  unfold win0CRead
  change win0CSmallForm win0XSmall win0YSmall pairPilotN
    (⟨10+(1:Fin 2).val, by decide⟩ : Fin 24) 21 = _
  rw [band_pureC_tail_arm_interval]
  rfl

theorem band_C11_zeroPilot_0925 :
  win0CRead 11 (0:Fin 34) = win0CArchived 11 0 := by
  unfold win0CRead
  change win0CSmallForm win0XSmall win0YSmall pairPilotN
    (⟨10+(1:Fin 2).val, by decide⟩ : Fin 24) 0 = _
  rw [band_pureC_tail_arm_interval]
  rfl

#print axioms band_C11_pilot_0925
#print axioms band_C11_zeroPilot_0925
end RectangularH3.LowDeficit.BAND
