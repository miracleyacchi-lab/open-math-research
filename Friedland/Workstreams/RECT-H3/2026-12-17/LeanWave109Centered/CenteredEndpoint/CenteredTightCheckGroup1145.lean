import CenteredTightRaw141

namespace CenteredTightRaw
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r5 : receipt 5 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r6 : receipt 6 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r7 : receipt 7 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r8 : receipt 8 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r9 : receipt 9 = true := by decide +kernel
#print axioms r5
end CenteredTightRaw
