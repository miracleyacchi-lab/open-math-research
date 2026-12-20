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
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pair00sum_mod_zero : pairNatSum pair00sub 13 % 1009 = 0 := by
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
/-- Carry the frozen scalar subtotal through the literal matrix bridge
without unfolding the 169 entries while checking the endpoint. -/
theorem literal_zero_from_first_column_sum
    (r : Fin 135) (row : Array Nat)
    (hrow : ∀ i j : Fin 13, pilotPairMatrix r (i,j) =
      (row.getD (13*i.val+j.val) 0 : ZMod 1009))
    (hnum : pairNatSum (fun i => pairNatSum (fun j =>
        row.getD (13*i+j) 0 * pairPilotNWord ((13*i+j)*34)) 13) 13 % 1009 = 0) :
    (pilotPairMatrix * pairPilotN) r 0 = 0 := by
  exact pairMatrix_mul_eq_zero_of_receipt r 0 row hrow
    (by simpa only [Fin.val_zero, Nat.add_zero] using hnum)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pairPilot_annihilation_cell0_chunked :
    (pilotPairMatrix * pairPilotN) 0 0 = 0 := by
  have hn : pairNatSum (fun i => pairNatSum (fun j =>
        pairPilotRow0.getD (13*i+j) 0 * pairPilotNWord ((13*i+j)*34)) 13) 13 % 1009 = 0 := by
    have he : pair00sub = (fun i => pairNatSum (fun j =>
        pairPilotRow0.getD (13*i+j) 0 * pairPilotNWord ((13*i+j)*34)) 13) := rfl
    rw [← he]
    exact pair00sum_mod_zero
  have hr : ∀ i j : Fin 13, pilotPairMatrix 0 (i,j) =
      (pairPilotRow0.getD (13*i.val+j.val) 0 : ZMod 1009) := by
    intro i j
    exact literal_pair_pilot_row0 i j
  exact literal_zero_from_first_column_sum 0 pairPilotRow0 hr hn

end RectangularH3.LowDeficit.BAND
