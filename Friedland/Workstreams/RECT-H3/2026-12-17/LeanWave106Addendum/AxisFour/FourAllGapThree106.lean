import FourGridWide106
import FourGapShortGrid106
import FourGapAllMiddle106

namespace RectangularH3.EarlyTransport46

/-- All widths at first axis four, at the original expected rank. -/
theorem third_gap_four_all106 {b : Nat} (hb : 4≤b) :
    GridSpan 4 b (4+b+1) (expected 4 b (4+b+1)) := by
  by_cases hlo : b≤16
  · exact third_gap_four_short106 b hb hlo
  by_cases hhi : 25≤b
  · exact third_gap_four_wide106 hhi
  have h : b=17 ∨ b=18 ∨ b=19 ∨ b=20 ∨ b=21 ∨ b=22 ∨ b=23 ∨ b=24 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FourPacket106.B17.grid
  · exact FourPacket106.B18.grid
  · exact FourPacket106.B19.grid
  · exact FourPacket106.B20.grid
  · exact FourPacket106.B21.grid
  · exact FourPacket106.B22.grid
  · exact FourPacket106.B23.grid
  · exact FourPacket106.B24.grid

#print axioms third_gap_four_all106
end RectangularH3.EarlyTransport46

