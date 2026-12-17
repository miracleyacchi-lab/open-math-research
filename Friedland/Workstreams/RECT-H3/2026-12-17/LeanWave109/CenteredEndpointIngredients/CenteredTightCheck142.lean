import CenteredTightRaw141

namespace CenteredTightRaw
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem check0 : receipt 0 = true := by decide +kernel
#print axioms check0
end CenteredTightRaw
