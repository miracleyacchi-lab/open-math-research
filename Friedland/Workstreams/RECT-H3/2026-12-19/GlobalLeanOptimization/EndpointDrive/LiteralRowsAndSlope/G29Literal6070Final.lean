import G29Literal6070Dot
import G29Literal6070XRead
import G29Literal6070YRead
namespace RectangularH3.External.G29
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem ordinaryPhysical607_bank0 :
    transposeRestricted01 reducedMod01 0 (ordinaryPick01 0 607)
      (literalSharedQVec01 0) = 0 := by
  apply ordinaryDot01_of_factorLists 0 607 row0X607 row0Y607
    (by decide +kernel) (by decide +kernel) factorsX0607 factorsY0607
  exact numeric607_0


#print axioms ordinaryPhysical607_bank0
end RectangularH3.External.G29
