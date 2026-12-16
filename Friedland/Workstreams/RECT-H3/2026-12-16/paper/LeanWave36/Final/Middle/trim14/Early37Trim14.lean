import EarlyRev14_29_35W32Grid
import Early33Trim18

namespace RectangularH3.Middle29.Early

def after14 := remove32 after18 14 29 35

theorem after14_count : after14.length=55 := by decide +kernel

theorem after14_iff : Roster32 after18 ↔ Roster32 after14 :=
  trim32 (a:=14) (b:=29) (c:=35) _ OrbitFixed28.reflected_grid_14_29_35

theorem fiftyseven_to_fiftyfive : Roster32 (outstanding.drop 2) ↔ Roster32 after14 :=
  after18_iff.trans after14_iff

#print axioms after14_count
#print axioms after14_iff
#print axioms fiftyseven_to_fiftyfive
end RectangularH3.Middle29.Early
