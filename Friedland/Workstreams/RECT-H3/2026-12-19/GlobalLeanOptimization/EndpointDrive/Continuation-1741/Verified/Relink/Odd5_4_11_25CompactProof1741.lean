import Odd5_4_11_25Grid

namespace RectangularH3.Packed5.Odd5_4_11_25
set_option maxRecDepth 16384
set_option maxHeartbeats 36000000

/-- Original C0 physical matrix block against the compact typed Data. -/
theorem compact_prG5_r0_1741 :
    checkWideBlock QQ prG_5__wide G_5 prG_5__carry 44 15 0 15 = true := by rfl

theorem grid_compact_odd1741 : GridSpan 4 11 25 29 :=
  RectangularH3.GF5.grid_of_factored5 cert valid (by decide)

end RectangularH3.Packed5.Odd5_4_11_25
