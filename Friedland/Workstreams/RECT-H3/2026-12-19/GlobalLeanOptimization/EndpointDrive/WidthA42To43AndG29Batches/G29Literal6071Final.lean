import G29Literal6071Dot
import G29Literal6071XRead
import G29Literal6071YRead
namespace RectangularH3.External.G29
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem ordinaryPhysical607_bank1 :
    transposeRestricted01 reducedMod01 1 (ordinaryPick01 1 607)
      (literalSharedQVec01 1) = 0 := by
  apply ordinaryDot01_of_factorLists 1 607 row1X607 row1Y607
    (by decide +kernel) (by decide +kernel) factorsX1607 factorsY1607
  exact numeric607_1


#print axioms ordinaryPhysical607_bank1
end RectangularH3.External.G29
