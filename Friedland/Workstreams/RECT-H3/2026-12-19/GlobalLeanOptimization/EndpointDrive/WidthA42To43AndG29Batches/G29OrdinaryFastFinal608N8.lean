import G29OrdinaryNatReadback
import G29OrdinaryFastIndex608N8
namespace RectangularH3.External.G29
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 14000
theorem ordinary_physical_zero608N8 (k : Fin 2) (j : Fin 8) :
    transposeRestricted01 reducedMod01 k (ordinaryPick01 k ⟨608+j.val,by omega⟩)
      (literalSharedQVec01 k) = 0 :=
  ordinaryDot_fast_of_zero k ⟨608+j.val,by omega⟩ (ordinaryFastZero608N8 k j)
#print axioms ordinary_physical_zero608N8
end RectangularH3.External.G29
