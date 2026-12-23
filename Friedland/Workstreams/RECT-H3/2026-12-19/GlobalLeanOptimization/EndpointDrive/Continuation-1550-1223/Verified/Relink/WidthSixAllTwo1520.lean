import ShortPaper679Grid1520
import WidthShortFourRays1442
import WidthSixShortEven1302
import WidthEarlyRankJump1520
namespace RectangularH3.WidthStep

/-- Odd a=6,d=2 has only one true jump base. The accepted exact physical
paper certificate and existing rank formula supply every odd width;
the already accepted even ray is untouched. -/
theorem grid_six_short_all_two1520 {b : ℕ} (hb : 6≤b) :
    GridSpan 6 b (b+2) (expected 6 b (b+2)) := by
  by_cases he:b%2=0
  · exact grid_six_short_even1302 hb he
  have base : GridSpan 6 7 9 (expected 6 7 9) := by
    rw [show expected 6 7 9=19 by decide +kernel]
    exact ShortPaper1520.grid_6_7_9_paper1520
  have hRay := width_short_ray1442 (a:=6) (b:=7) (d:=2)
    (by decide) (by decide) (by decide) base (by
      intro n
      rw [expected_six_short1302 (by omega),expected_six_short1302 (by omega)]
      omega)
  obtain ⟨n,hn⟩ : ∃ n,b=7+2*n := ⟨(b-7)/2,by omega⟩
  rw [hn]
  exact hRay n

#print axioms grid_six_short_all_two1520
end RectangularH3.WidthStep

namespace RectangularH3.Backwards107

def sixShortTwoHit1520 : Scope := fun a b c=>a=6 ∧ c=b+2

theorem valid_six_short_two1520 : Valid sixShortTwoHit1520 := by
  rintro a b c hs ⟨rfl,rfl⟩
  exact WidthStep.grid_six_short_all_two1520 hs.ordered₁

/-- Consume the new actual ray in the precise early jump obligation,
without a new official cut, no extra Cap Q. -/
theorem early_rank_jump_six_consume1520 (Q : Scope) :
    (∀ {a b c},Strict a b c→Q a b c→c≤L a b+4→
      ¬shortEarlyClosedHit1442 a b c→earlyRankJump1520 a b c→GridSpan a b c (expected a b c)) ↔
    (∀ {a b c},Strict a b c→Q a b c→c≤L a b+4→
      ¬shortEarlyClosedHit1442 a b c→earlyRankJump1520 a b c→
      ¬sixShortTwoHit1520 a b c→GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hQ hc hOld hJump _
    exact h hs hQ hc hOld hJump
  · intro h a b c hs hQ hc hOld hJump
    by_cases hSix:sixShortTwoHit1520 a b c
    · exact valid_six_short_two1520 hs hSix
    · exact h hs hQ hc hOld hJump hSix

#print axioms valid_six_short_two1520
#print axioms early_rank_jump_six_consume1520
end RectangularH3.Backwards107
