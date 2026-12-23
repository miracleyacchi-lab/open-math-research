import WidthFiveAllShort1442
import WidthShortRaysValid1442
import WidthSeamValid1442
namespace RectangularH3.Backwards107

/-- The union counts a=5 only once, since the full a=5 short sector
already subsumes both previous a=5 rays. The actual accepted original
seam and further width rays are the only additional exclusions. -/
def shortEarlyClosedHit1442 : Scope := fun a b c =>
  widthSeamAllHit1442 a b c ∨
  (fiveAllShortHit1442 a b c ∧ c<L a b) ∨
  (5<a ∧ widthShortRaysHit1442 a b c)

theorem valid_short_early_closed1442 : Valid shortEarlyClosedHit1442 := by
  intro a b c hs h
  rcases h with h|⟨h,_⟩|⟨_,h⟩
  · exact valid_width_seam_all1442 hs h
  · exact valid_five_all_short1442 hs h
  · exact valid_width_short_rays1442 hs h

/-- Exact early leaf in DirectUnboundedBandResidual1225.
Q is already the original true-top predicate in its consumer; there is
no extra Cap Q assumption and the other five leaves are unchanged. -/
theorem early_short_consume1442 (Q : Scope) :
    (∀ {a b c},Strict a b c→Q a b c→c≤L a b+4→
        GridSpan a b c (expected a b c)) ↔
    (∀ {a b c},Strict a b c→Q a b c→c≤L a b+4→
        ¬shortEarlyClosedHit1442 a b c→GridSpan a b c (expected a b c)) := by
  constructor
  · intro h a b c hs hQ hLeaf _
    exact h hs hQ hLeaf
  · intro h a b c hs hQ hLeaf
    by_cases hSolved : shortEarlyClosedHit1442 a b c
    · exact valid_short_early_closed1442 hs hSolved
    · exact h hs hQ hLeaf hSolved

#print axioms valid_short_early_closed1442
#print axioms early_short_consume1442
end RectangularH3.Backwards107
