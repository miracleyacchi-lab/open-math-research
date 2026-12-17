import CenteredTightRaw141

namespace CenteredTightRaw
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r0 : receipt 0 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r1 : receipt 1 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r2 : receipt 2 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r3 : receipt 3 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r4 : receipt 4 = true := by decide +kernel
#print axioms r0
end CenteredTightRaw
