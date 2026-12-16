import Wave14NearRank
import PureFirstGap

namespace RectangularH3.SubmissionWave14
theorem grid_four_near_three {a b c : ℕ} (hs : Strict a b c) (h : FourNearThree a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨rfl,rfl,q,rfl⟩ := h
  have hb := hs.ordered₁
  rw [four_gap_rank (by omega)]
  simpa [Nat.mul_comm q 3] using OneSided.b_multiple_three_first_gap q (by omega)

#print axioms grid_four_near_three
end RectangularH3.SubmissionWave14
