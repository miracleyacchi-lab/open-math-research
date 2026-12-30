import QRNativeCycleSummedArithmeticV3_2039
namespace FAHall2039
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
/-- Original two exceptional relaxed-convex rows, now one exact bounded
    constant-vertex scan each. Source-only pilot, not checked. -/
theorem qrNativeSummed1618191 : qrNativeCycleSummedScan2039 18 32 97 63 191 4 5=true := by
  decide +kernel
theorem qrNativeSummed2021296 : qrNativeCycleSummedScan2039 21 39 124 93 296 4 5=true := by
  decide +kernel
#print axioms qrNativeSummed1618191
#print axioms qrNativeSummed2021296
end FAHall2039
