import FBCertPair04InvM
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBCertPair04
set_option maxHeartbeats 300000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
def idxD (j : Fin 5) : Fin 1 := ⟨j.val/5, by omega⟩
def idxG (j : Fin 5) : Fin 5 := ⟨j.val%5, by omega⟩
theorem entryNatDirect : ∀ (i : Fin 5) (j : Fin 5), IMA i j = (JV (idxD j) i * FW (idxG j) i)%1009 := by decide +kernel

#check entryNatDirect
end RectangularH3.FBOriginalV24.FBCertPair04
