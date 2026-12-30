import QRNativeRosterPilotReuse2039

/- SOURCE ONLY; do not run without explicit bounded slot. -/
namespace FAHall2039
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

theorem qrNativeRosterChunk10OK2039 : qrNativeRosterChunk10_2039.all qrNativeKeyOK2039=true := by
  decide +kernel
#print axioms qrNativeRosterChunk10OK2039

theorem qrNativeRosterChunk11OK2039 : qrNativeRosterChunk11_2039.all qrNativeKeyOK2039=true := by
  decide +kernel
#print axioms qrNativeRosterChunk11OK2039

theorem qrNativeRosterChunk12OK2039 : qrNativeRosterChunk12_2039.all qrNativeKeyOK2039=true := by
  simp only [qrNativeRosterChunk12_2039,List.all_cons,List.all_nil,qrNativePilot1618191KeyOK2039] <;> decide +kernel
#print axioms qrNativeRosterChunk12OK2039

theorem qrNativeRosterChunk13OK2039 : qrNativeRosterChunk13_2039.all qrNativeKeyOK2039=true := by
  decide +kernel
#print axioms qrNativeRosterChunk13OK2039

theorem qrNativeRosterChunk14OK2039 : qrNativeRosterChunk14_2039.all qrNativeKeyOK2039=true := by
  decide +kernel
#print axioms qrNativeRosterChunk14OK2039

end FAHall2039
