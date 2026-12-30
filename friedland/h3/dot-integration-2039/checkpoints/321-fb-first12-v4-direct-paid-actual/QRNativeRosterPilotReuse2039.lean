import QRNativeRoster596Data2039
import QRNativeSummedArithmeticPilotV2_2039

/- SOURCE ONLY. Accepted exact two scalar scans are reused; only other
   literal key gates (bounds/minimum t) are checked for these two rows.
   Do not replay their QR scan or infer geometry. -/
namespace FAHall2039
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000

theorem qrNativePilot1618191KeyOK2039 : qrNativeKeyOK2039 ⟨16,18,63,191,4,5⟩=true := by
  unfold qrNativeKeyOK2039
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  change qrNativeCycleSummedScan2039 18 32 97 63 191 4 5=true
  exact qrNativeSummed1618191

theorem qrNativePilot2021296KeyOK2039 : qrNativeKeyOK2039 ⟨20,21,93,296,4,5⟩=true := by
  unfold qrNativeKeyOK2039
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  change qrNativeCycleSummedScan2039 21 39 124 93 296 4 5=true
  exact qrNativeSummed2021296

#print axioms qrNativePilot1618191KeyOK2039
#print axioms qrNativePilot2021296KeyOK2039
end FAHall2039
