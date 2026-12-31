import ClaudeR1327
import JoinedClaudeF
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
namespace RectangularH3.ClaudeU2
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Remove every format with the integer pivot chart of
`ClaudeChart.Chart` (the a≥12 second-leaf chart without `12 ≤ a`; proof
`ClaudeChart.grid`, transferred in JoinedClaudeF). -/
def after1328 (S:Scope) : Scope := rest1160 ClaudeChart.Chart (after1327 S)

/-- R is equivalent to the port on `after1328 S`, with no hypothesis. -/
theorem r1328 : secondPort1113 (after1267 S) ↔ secondPort1113 (after1328 S) :=
  r1327.trans (portRest (fun st p _=>ClaudeChart.grid st p))

#print axioms r1328

/-- The open residual, stated with its full definition. -/
theorem r1328_target_unfolds :
    secondPort1113 (after1328 (U2Sector40.trim1112 (tail1098 U2Sector40.bounds1086
      U2Sector40.region1086 U2Sector40.further1094))) =
    secondPort1113 (rest1160 ClaudeChart.Chart (rest1160 bandAuto (after1326
      (U2Sector40.trim1112 (tail1098 U2Sector40.bounds1086 U2Sector40.region1086
        U2Sector40.further1094))))) := rfl
end RectangularH3.ClaudeU2
