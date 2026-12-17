import CenteredTightRaw141

namespace CenteredTightRaw
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r10 : receipt 10 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r11 : receipt 11 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r12 : receipt 12 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r13 : receipt 13 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem r14 : receipt 14 = true := by decide +kernel
#print axioms r10
end CenteredTightRaw
