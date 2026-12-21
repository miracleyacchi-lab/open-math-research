import D8TerminalLocalWords0
import G29PackedProductRow
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
namespace RectangularH3.LowDeficit.BAND.D8Terminal
open RectangularH3.Packet.G29Packed D8WidePair1139
open scoped BigOperators
private abbrev base : Nat := 2^32
def l0 (s : Fin 13) : Nat := (#[1,366,960,649,165,95,914,568,71,361,274,963,905] : Array Nat)[s.val]!
def r0 (k : Fin 57) : Nat := (#[26,820,522,676,450,93,230,378,276,743,755,605,80,328,526,842,91,245,144,208,398,918,15,733,475,703,773,678,646,222,500,41,611,586,773,324,837,598,518,6,597,238,690,983,989,923,352,557,106,117,244,633,436,734,861,198,362] : Array Nat)[k.val]!
def q0 (k : Fin 57) : Nat := (#[2669,2875,2132,2769,1204,2243,2031,2539,1644,2384,2163,2343,2770,2092,3056,1438,2417,2139,2492,1719,2544,2633,1643,1013,2273,2030,1856,1881,2100,2309,1775,1955,1750,2616,1575,2588,1874,1653,2137,2062,2137,1886,2785,1642,2257,2111,2521,3301,1872,2612,3057,2153,1725,2804,2567,1851,1811] : Array Nat)[k.val]!
theorem lit0_mask (s : Fin 13) : lit0 s &&& bandWideMask1139 57 = lit0 s := by
  fin_cases s <;> decide +kernel
theorem lit0_pack :
    (∑ s : Fin 13, l0 s * lit0 s) =
      pack base (List.ofFn r0) + 1009 * pack base (List.ofFn q0) := by
  decide +kernel
theorem l0_bound (s : Fin 13) : l0 s < 1009 := by
  fin_cases s <;> decide +kernel
theorem r0_bound (k : Fin 57) : r0 k < 1009 := by
  fin_cases k <;> decide +kernel
theorem q0_bound (k : Fin 57) : r0 k + 1009*q0 k < base := by
  fin_cases k <;> decide +kernel
#print axioms lit0_mask
#print axioms lit0_pack
#print axioms l0_bound
#print axioms r0_bound
#print axioms q0_bound
end RectangularH3.LowDeficit.BAND.D8Terminal
