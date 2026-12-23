import FourP40Excess0933
import FourP39Remainder0853

namespace RectangularH3.Backwards107

/-- No unbounded-width branch is overlooked at fixed excess. When s is at
most half of L, this is the actual old remainder cut. In the complementary
case, the exact linear bound follows from its strict inequality. -/
theorem four_p40_width_bounds1015 {b c s : ℕ}
    (hs : Strict 4 b c) (hp : scopeAfterFourFirstExcess0933 4 b c)
    (htop : c=smallRankHigh0225 4 b (expected 4 b c))
    (he : deficit 4 b c=L 4 b+s) (hb : 10≤b) (hs0 : 0<s) :
    3≤s ∧ b+s+2≤4*s*(s+2) ∧
      (2*s>L 4 b → b+3≤2*s) := by
  have hs3 := (four_p40_excess_residual0933 hs hp he hs0).resolve_left (by omega)
  have hL : L 4 b=b+2 := by unfold L; omega
  refine ⟨hs3,?_,fun h=>by omega⟩
  by_cases hhalf : 2*s≤L 4 b
  · exact four_p39_remainder_bound0853 hs hp.1 htop he hs3 hhalf
  · have h3s : 3*s≤4*s*(s+2) := by nlinarith
    omega

#print axioms four_p40_width_bounds1015
end RectangularH3.Backwards107
