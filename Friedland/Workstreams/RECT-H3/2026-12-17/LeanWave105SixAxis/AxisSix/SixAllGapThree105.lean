import SixEightGapThree104
import SixSplitGrid105
import ThirdSmallExactGates104
import ThirdDirectFourUnified103
import SixPacketB28W105
import SixPacketB31W105
import SixPacketB32W105
import SixPacketB33W105
import SixPacketB34W105
import SixPacketB35W105
import SixPacketB36W105
import SixPacketB37W105
import SixPacketB38W105
import SixPacketB39W105
import SixPacketB40W105
import SixPacketB41W105
import SixPacketB42W105
import SixPacketB43W105
import SixPacketB44W105
namespace RectangularH3.EarlyTransport46
/-- All widths with first axis six in the original third-gap GridSpan. -/
theorem third_gap_six_all105 {b : Nat} (hb : 6 ≤ b) : GridSpan 6 b (6+b+1) (expected 6 b (6+b+1)) := by
  by_cases hlo : b ≤ 18
  · exact third_gap_low_widths_6_104 b hb hlo
  by_cases hhi : b ≤ 44
  · have h : b=19 ∨ b=20 ∨ b=21 ∨ b=22 ∨ b=23 ∨ b=24 ∨ b=25 ∨ b=26 ∨ b=27 ∨ b=28 ∨ b=29 ∨ b=30 ∨ b=31 ∨ b=32 ∨ b=33 ∨ b=34 ∨ b=35 ∨ b=36 ∨ b=37 ∨ b=38 ∨ b=39 ∨ b=40 ∨ b=41 ∨ b=42 ∨ b=43 ∨ b=44 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact six_grid_19_105
    · exact six_grid_20_105
    · exact six_grid_21_105
    · exact six_grid_22_105
    · exact six_grid_23_105
    · exact six_grid_24_105
    · exact six_grid_25_105
    · exact six_grid_26_105
    · exact six_grid_27_105
    · exact SixPacket105.B28.grid
    · exact six_grid_29_105
    · exact six_grid_30_105
    · exact SixPacket105.B31.grid
    · exact SixPacket105.B32.grid
    · exact SixPacket105.B33.grid
    · exact SixPacket105.B34.grid
    · exact SixPacket105.B35.grid
    · exact SixPacket105.B36.grid
    · exact SixPacket105.B37.grid
    · exact SixPacket105.B38.grid
    · exact SixPacket105.B39.grid
    · exact SixPacket105.B40.grid
    · exact SixPacket105.B41.grid
    · exact SixPacket105.B42.grid
    · exact SixPacket105.B43.grid
    · exact SixPacket105.B44.grid
  exact third_gap_direct_four_unified103 (by decide) (by omega) ((third_six_direct_iff104 b).2 (by omega))
#print axioms third_gap_six_all105
end RectangularH3.EarlyTransport46
