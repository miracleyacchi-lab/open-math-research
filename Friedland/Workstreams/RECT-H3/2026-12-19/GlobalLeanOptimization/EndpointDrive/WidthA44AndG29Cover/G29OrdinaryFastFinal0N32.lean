import G29OrdinaryNatReadback
import G29OrdinaryFastIndex0N32
namespace RectangularH3.External.G29
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 14000
theorem ordinary_physical_zero0N32 (k : Fin 2) (j : Fin 32) :
    transposeRestricted01 reducedMod01 k (ordinaryPick01 k ⟨0+j.val,by omega⟩)
      (literalSharedQVec01 k) = 0 :=
  ordinaryDot_fast_of_zero k ⟨0+j.val,by omega⟩ (ordinaryFastZero0N32 k j)
#print axioms ordinary_physical_zero0N32
end RectangularH3.External.G29
