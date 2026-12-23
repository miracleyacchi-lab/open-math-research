import ShortPaper6811Grid1550
import WidthSixAllTwo1520
namespace RectangularH3.WidthStep

/-- The only remaining even-width jump is the exact paper base 6×8×11.
The smaller even base uses the existing Pencil gate. -/
theorem grid_six_short_all_three1550 {b : ℕ} (hb : 6≤b) :
    GridSpan 6 b (b+3) (expected 6 b (b+3)) := by
  by_cases he:b%2=1
  · exact grid_six_short_odd1442 hb he
  by_cases h6:b<8
  · have h:b=6 := by omega
    subst b
    exact ShortPencil.Wide.certified_grid (by decide +kernel)
  have base : GridSpan 6 8 11 (expected 6 8 11) := by
    rw [show expected 6 8 11=23 by decide +kernel]
    exact ShortPaper1520.grid_6_8_11_paper1550
  have hRay := width_short_ray1442 (a:=6) (b:=8) (d:=3)
    (by decide) (by decide) (by decide) base (by
      intro n
      rw [expected_six_short_odd1442 (by omega),expected_six_short_odd1442 (by omega)]
      omega)
  obtain ⟨n,hn⟩ : ∃ n,b=8+2*n := ⟨(b-8)/2,by omega⟩
  rw [hn]
  exact hRay n

#print axioms grid_six_short_all_three1550
end RectangularH3.WidthStep
namespace RectangularH3.Backwards107

def sixShortThreeHit1550 : Scope := fun a b c=>a=6 ∧ c=b+3

theorem valid_six_short_three1550 : Valid sixShortThreeHit1550 := by
  rintro a b c hs ⟨rfl,rfl⟩
  exact WidthStep.grid_six_short_all_three1550 hs.ordered₁

/-- Consume the new actual ray on exactly the same Q and actual jump predicate. -/
theorem early_rank_jump_six_three_consume1550 (Q : Scope) :
    (∀ {a b c},Strict a b c→Q a b c→c≤L a b+4→
      ¬shortEarlyClosedHit1442 a b c→earlyRankJump1520 a b c→
      ¬sixShortTwoHit1520 a b c→GridSpan a b c (expected a b c)) ↔
    (∀ {a b c},Strict a b c→Q a b c→c≤L a b+4→
      ¬shortEarlyClosedHit1442 a b c→earlyRankJump1520 a b c→
      ¬sixShortTwoHit1520 a b c→¬sixShortThreeHit1550 a b c→
      GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hQ hc hOld hJump hTwo _
    exact h hs hQ hc hOld hJump hTwo
  · intro h a b c hs hQ hc hOld hJump hTwo
    by_cases hSix:sixShortThreeHit1550 a b c
    · exact valid_six_short_three1550 hs hSix
    · exact h hs hQ hc hOld hJump hTwo hSix
#print axioms valid_six_short_three1550
#print axioms early_rank_jump_six_three_consume1550
end RectangularH3.Backwards107
