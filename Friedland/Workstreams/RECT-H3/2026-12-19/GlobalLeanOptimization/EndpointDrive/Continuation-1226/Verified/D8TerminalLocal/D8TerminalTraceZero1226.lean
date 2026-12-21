import D8TerminalLocalStep1226
import D8TerminalTraceRead1226

namespace RectangularH3.LowDeficit.BAND.D8Terminal
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
open Matrix

/-- The actual physical terminal functional vanishes only at zero when
applied to the exact original trace's last-window coordinates.  The full
carry and kernel validity of earlier recorded bases are separate. -/
theorem terminal_trace_zero1226
    (x : windowVars (c := 375) (f := 8) case3aD8Cap1104 termDim1226 61 → F)
    (hx : case3aD8Test1104 D8WidePair1139.pairBasis 61
      (bandPreRead1104 case3aD8Cap1104 termDim1226 61 traceTermFresh1226
        (bandAllRead1104 case3aD8Cap1104 termDim1226 traceTermFresh1226 traceTermBank1226 61) x) = 0) :
    x = 0 := by
  obtain ⟨z, hz⟩ := terminal_step_original_pair1226 traceTermFresh1226
    termDim1226 traceTermBank1226 termDim61_1226 trace_fresh373_read1226
    trace_fresh374_read1226 trace_tail60_read1226 x hx
  have hB : traceTermBank1226 61 = 0 := by
    ext i j
    exact Fin.elim0 j
  rw [hB, Matrix.zero_mulVec] at hz
  exact hz.symm

#print axioms terminal_trace_zero1226
end RectangularH3.LowDeficit.BAND.D8Terminal
