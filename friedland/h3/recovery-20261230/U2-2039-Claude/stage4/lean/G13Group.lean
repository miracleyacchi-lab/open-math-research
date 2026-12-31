import G13L
import G13G
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace RectangularH3.ClaudeGale.G13
open RectangularH3.ClaudeGale Fast
theorem grp : Gale.M2TruePeriodGroup6592135 5 18 53 13 30:=group D allL allG
#print axioms grp
end RectangularH3.ClaudeGale.G13
