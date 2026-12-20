import BandPair00Subtotal0
import BandPair00Subtotal1
import BandPair00Subtotal2
import BandPair00Subtotal3
import BandPair00Subtotal4
import BandPair00Subtotal5
import BandPair00Subtotal6
import BandPair00Subtotal7
import BandPair00Subtotal8
import BandPair00Subtotal9
import BandPair00Subtotal10
import BandPair00Subtotal11
import BandPair00Subtotal12
namespace RectangularH3.LowDeficit.BAND
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
theorem pairPilot_annihilation_cell0_chunked :
    (pilotPairMatrix * pairPilotN) 0 0 = 0 := by
  apply pairMatrix_mul_eq_zero_of_receipt 0 0 pairPilotRow0 literal_pair_pilot_row0
  change pairNatSum pair00sub 13 % 1009 = 0
  rw [← fin_sum_eq_pairNatSum 13 pair00sub]
  have hsub (i : Fin 13) : pair00sub i.val = pair00totals.getD i.val 0 := by
    fin_cases i
    · exact pair00subtotal0
    · exact pair00subtotal1
    · exact pair00subtotal2
    · exact pair00subtotal3
    · exact pair00subtotal4
    · exact pair00subtotal5
    · exact pair00subtotal6
    · exact pair00subtotal7
    · exact pair00subtotal8
    · exact pair00subtotal9
    · exact pair00subtotal10
    · exact pair00subtotal11
    · exact pair00subtotal12
  simp only [hsub]
  decide +kernel
end RectangularH3.LowDeficit.BAND
