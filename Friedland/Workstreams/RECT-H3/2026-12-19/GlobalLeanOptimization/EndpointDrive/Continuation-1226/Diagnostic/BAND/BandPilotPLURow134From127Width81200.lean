import BandPilotTriangularFactors1200
import BandPackedRowReceipt1104
import BandPairPivotWordReadback1104
import BandPairPilotRow134

namespace RectangularH3.LowDeficit.BAND
open Matrix RectangularH3.Packet.G29Packed
open scoped Matrix BigOperators

set_option maxRecDepth 4500
set_option maxHeartbeats 2200000

private def cols : Fin 8 → Fin 135 := fun j => ⟨127+j.val, by omega⟩
private def q : Fin 8 → Nat := fun j => (#[35105, 38106, 39705, 37603, 35623, 36568, 36869, 38835] : Array Nat).getD j.val 0
private def r : Fin 8 → ZMod 1009 :=
  fun j => (pairPilotRow134.getD (cols j).val 0 : ZMod 1009)
private abbrev B : Nat := 2^28

theorem pilot_plu_row134From127Width8_1200 (j : Fin 8) :
    (pairPivotLower1200 * pairPivotUpper1200) 134 (cols j) =
      pairActualPivot1015 134 (cols j) := by
  rw [pair_actual_pivot_word_1104 134 pairPilotRow134 literal_pair_pilot_row134]
  exact band_row_of_exact_pack_1104 (B := B) (by decide) (by decide)
    pairPivotLower1200 pairPivotUpper1200 134 cols r q
    (by decide +kernel) (by decide +kernel) j

#print axioms pilot_plu_row134From127Width8_1200
end RectangularH3.LowDeficit.BAND
