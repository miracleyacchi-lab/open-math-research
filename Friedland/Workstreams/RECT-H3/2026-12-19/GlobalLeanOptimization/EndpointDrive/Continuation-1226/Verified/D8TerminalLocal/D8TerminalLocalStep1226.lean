import D8TerminalLocalAllArms
import BandD8TerminalLocalApplication1147

namespace RectangularH3.LowDeficit.BAND.D8Terminal
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

/-- Specialize the terminal consumer to the original pairBasis, supplying the
physical C436 rows rather than assuming equality with the recorded factors. -/
theorem terminal_step_original_pair1226
    (fresh : Fin 375 → Matrix U E F) (dim : ℕ → ℕ)
    (B : (j : ℕ) → Matrix (windowVars (c := 375) (f := 8) case3aD8Cap1104 dim j)
      (Fin (dim (j+1))) F)
    (h61 : dim 61 = 3)
    (hOld : fresh ⟨373, by decide⟩ = fresh373)
    (hNew : fresh ⟨374, by decide⟩ = fresh374)
    (hB : terminalTail dim B h61 = tail60)
    (x : windowVars (c := 375) (f := 8) case3aD8Cap1104 dim 61 → F)
    (hx : case3aD8Test1104 D8WidePair1139.pairBasis 61
      (bandPreRead1104 case3aD8Cap1104 dim 61 fresh
        (bandAllRead1104 case3aD8Cap1104 dim fresh B 61) x) = 0) :
    ∃ z, (B 61).mulVec z = x :=
  terminal_step_of_exact_factors1147 D8WidePair1139.pairBasis fresh dim B h61
    terminalArm_all_local hOld hNew hB x hx

#print axioms terminal_step_original_pair1226
end RectangularH3.LowDeficit.BAND.D8Terminal
