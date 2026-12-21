import D8TerminalLocalArm0
import D8TerminalLocalArm1
import D8TerminalLocalArm2
import D8TerminalLocalArm3
import D8TerminalLocalArm4
import D8TerminalLocalArm5
import D8TerminalLocalArm6
import D8TerminalLocalArm7
import D8TerminalLocalArm8
import D8TerminalLocalArm9
import D8TerminalLocalArm10
namespace RectangularH3.LowDeficit.BAND.D8Terminal
open D8WidePair1139
set_option maxRecDepth 30000
theorem terminalArm_all_local (i : J) (k : U) :
    case3aD8C1104 pairBasis (⟨436,by decide⟩ : Fin case3aD8Input1104.r) (readRow i) k =
      selectedArm i k := by
  fin_cases i
  · exact terminalArm0_local k
  · exact terminalArm1_local k
  · exact terminalArm2_local k
  · exact terminalArm3_local k
  · exact terminalArm4_local k
  · exact terminalArm5_local k
  · exact terminalArm6_local k
  · exact terminalArm7_local k
  · exact terminalArm8_local k
  · exact terminalArm9_local k
  · exact terminalArm10_local k
#print axioms terminalArm_all_local
end RectangularH3.LowDeficit.BAND.D8Terminal
