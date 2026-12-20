import BandPairKernelCompose
import Mathlib.Tactic.FinCases

namespace RectangularH3.LowDeficit.BAND
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
def pair00sub (i : Nat) : Nat :=
  pairNatSum (fun j => pairPilotRow0.getD (13*i+j) 0 * pairPilotNWord ((13*i+j)*34)) 13
def pair00totals : Array Nat := #[4603807,3558858,3721950,4009011,3223765,3765383,4362897,3016341,4091284,4997486,1510691,0,0]

end RectangularH3.LowDeficit.BAND
