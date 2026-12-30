import QRNativeRosterPilotReuse2039

/- SOURCE ONLY; do not run without explicit bounded slot. -/
namespace FAHall2039
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

theorem qrNativeRosterChunk30OK2039 : qrNativeRosterChunk30_2039.all qrNativeKeyOK2039=true := by
  decide +kernel
#print axioms qrNativeRosterChunk30OK2039

theorem qrNativeRosterChunk31OK2039 : qrNativeRosterChunk31_2039.all qrNativeKeyOK2039=true := by
  decide +kernel
#print axioms qrNativeRosterChunk31OK2039

theorem qrNativeRosterChunk32OK2039 : qrNativeRosterChunk32_2039.all qrNativeKeyOK2039=true := by
  simp only [qrNativeRosterChunk32_2039,List.all_cons,List.all_nil,qrNativePilot2021296KeyOK2039] <;> decide +kernel
#print axioms qrNativeRosterChunk32OK2039

theorem qrNativeRosterChunk33OK2039 : qrNativeRosterChunk33_2039.all qrNativeKeyOK2039=true := by
  decide +kernel
#print axioms qrNativeRosterChunk33OK2039

theorem qrNativeRosterChunk34OK2039 : qrNativeRosterChunk34_2039.all qrNativeKeyOK2039=true := by
  decide +kernel
#print axioms qrNativeRosterChunk34OK2039

end FAHall2039
