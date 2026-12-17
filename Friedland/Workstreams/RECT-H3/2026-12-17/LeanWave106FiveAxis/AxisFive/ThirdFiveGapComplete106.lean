import FiveSmallThirdGrid106
import FiveThirdGrid21W104
import ThirdFiveDirectGrid103
import ThirdFourOwnerWidth101
import Mathlib.Tactic.IntervalCases
import FivePacketB23W106
import FivePacketB25W106
import FivePacketB27W106
import FivePacketB29W106
import FivePacketB31W106
import FivePacketB33W106
import FivePacketB35W106
import FivePacketB37W106
import FivePacketB39W106
import FivePacketB41W106
import FivePacketB43W106
import FivePacketB45W106
import FivePacketB47W106
import FivePacketB49W106
import FivePacketB51W106
import FivePacketB53W106
import FivePacketB55W106
import FivePacketB57W106
import FivePacketB59W106
import FivePacketB61W106
import FivePacketB63W106
namespace RectangularH3.EarlyTransport46
open scoped Nat
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

theorem third_gap_five_grid106 {b : Nat} (hb : 5≤b) :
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
    · exact FivePacket106.B31.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B33.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B35.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B37.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B39.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B41.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B43.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B45.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B47.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B49.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B51.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B53.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B55.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B57.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B59.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B61.grid
    · exact third_gap_five_direct_grid103 (by decide +kernel)
    · exact FivePacket106.B63.grid

#print axioms third_gap_five_grid106
end RectangularH3.EarlyTransport46
