import FiveSmallThirdGrid106
import FiveThirdGrid21W104
import ThirdFiveDirectGrid103
import ThirdFourOwnerWidth101
import Mathlib.Tactic.IntervalCases
import FivePacketB23W106
import FivePacketB25W106
import FivePacketB27W106
import FivePacketB29W106
namespace RectangularH3.EarlyTransport46
open scoped Nat
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

theorem third_gap_five_grid_checked106 {b : Nat} (hb : 5≤b) (scope : b≤29 ∨ b%2=0 ∨ 64≤b) :
    GridSpan 5 b (5+b+1) (expected 5 b (5+b+1)) := by
  by_cases h : 64≤b
  · apply third_gap_five_direct_grid103
    exact (third_four_owner_width101 (a:=5) (by decide) (by omega : (3*5-1)*(2*5-1)<2*b)).2
  · have h' : b≤63 := by omega
    interval_cases b
    · exact five_small_third_5W106
    · exact five_small_third_6W106
    · exact five_small_third_7W106
    · exact five_small_third_8W106
    · exact five_small_third_9W106
    · exact five_small_third_10W106
    · exact five_small_third_11W106
    · exact five_small_third_12W106
    · exact five_small_third_13W106
    · exact five_small_third_14W106
    · exact five_small_third_15W106
    · exact five_small_third_16W106
    · exact five_small_third_17W106
    · exact five_small_third_18W106
    · exact five_small_third_19W106
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact five_third_grid21W104
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B23.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B25.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B27.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B29.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · omega

#print axioms third_gap_five_grid_checked106
end RectangularH3.EarlyTransport46
