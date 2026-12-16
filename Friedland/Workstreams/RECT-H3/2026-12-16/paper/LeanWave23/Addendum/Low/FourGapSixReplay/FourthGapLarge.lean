import FourthGapThree
import FourthGapFour
import FourthGapFive

namespace RectangularH3.OneSided.Many.TailPlus.Fourth

/-- No congruence class is omitted once the actual critical rank is 2b+4. -/
theorem fourth_gap_large (b : ℕ) (hb : 13≤b) :
    GridSpan 4 b (b+6) (expected 4 b (b+6)) := by
  have hr : b%6=0 ∨ b%6=1 ∨ b%6=2 ∨ b%6=3 ∨ b%6=4 ∨ b%6=5 := by omega
  rcases hr with h | h | h | h | h | h
  · apply Many.long_gap b 4 (by omega) (by decide)
    · omega
    · omega
  · apply Unary.long_gap_offset_one b 4 (by omega) (by decide)
    · omega
    · omega
  · apply Offset.long_gap_offset_two b 4 (by omega) (by decide)
    · omega
    · omega
  · exact fourth_gap_three b hb h
  · exact fourth_gap_four b hb h
  · exact fourth_gap_five b hb h

#print axioms fourth_gap_large
end RectangularH3.OneSided.Many.TailPlus.Fourth
