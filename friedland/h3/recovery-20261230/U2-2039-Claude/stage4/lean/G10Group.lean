import G10L
import G10G
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace RectangularH3.ClaudeGale.G10
open RectangularH3.ClaudeGale Fast
theorem grp : Gale.M2TruePeriodGroup6592135 5 18 53 10 23:=group D allL allG
#print axioms grp
end RectangularH3.ClaudeGale.G10
