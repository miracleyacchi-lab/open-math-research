import P40ScopeReplayKernel1015
import MixedShortHit0853
open Lean Elab Command
set_option Elab.async false
run_cmd x2Replay1015 "/workspace/scratch/2ad3bf610b58/h3-root-0812/X2ArithmeticGridR1/AllMarkedShortArithmeticGrid0812.olean" ["RectangularH3.Backwards107.allMarkedShortHit0812._proof_1", "RectangularH3.Backwards107.allMarkedShortHit0812"]

namespace RectangularH3.Backwards107
theorem all_marked_short_hit_implies_mixed1015 {a b c : ℕ}
    (h : allMarkedShortHit0812 a b c) : mixedShortHit0853 a b c := by
  unfold allMarkedShortHit0812 at h
  obtain ⟨ha,h⟩ := h
  let _ : NeZero a := ⟨by omega⟩
  obtain ⟨k,G,y,δ,σ,hk,hka,hc0,hc1,hc2,hG,hD,hK,hOut,hBasic,hMass,hC,
    hi,hj,hShort,h78,hX1a,hX1b,h75⟩ := h
  refine ⟨ha,k,G,y,δ,σ,hk,hka,hc0,hc1,hc2,hG,hD,hK,hOut,hBasic,hMass,hC,
    hShort,?_,?_,?_,?_,h75⟩
  · intro g
    have hg := h78 g
    have hn := Nat.ne_of_gt (hi g)
    dsimp only at hn hg ⊢
    simp only [if_neg hn] at hg ⊢
    exact hg
  · intro g _
    exact hX1a g
  · intro g _
    exact hX1b g
  · intro g hz
    exact False.elim ((Nat.ne_of_gt (hj g)) hz)
#print axioms all_marked_short_hit_implies_mixed1015
end RectangularH3.Backwards107
