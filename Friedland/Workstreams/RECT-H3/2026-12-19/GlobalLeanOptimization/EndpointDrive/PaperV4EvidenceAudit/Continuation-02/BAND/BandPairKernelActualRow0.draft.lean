import BandPairPilotKernelTables
import BandPairPilotRow0

namespace RectangularH3.LowDeficit.BAND
open scoped BigOperators Matrix
open Matrix

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 40000000 in
theorem pairPilot_annihilation_row0 :
    ∀ j : Fin 34, (pairMatrix pilot1395.coordX pilot1395.coordY * pairPilotN) 0 j = 0 := by
  have hnum : ∀ f : Fin 34, (∑ i : Fin 13, ∑ j : Fin 13,
      pairPilotRow0.getD (13*i.val+j.val) 0 *
        pairPilotNWord ((13*i.val+j.val)*34+f.val)) % 1009 = 0 := by
    intro i
    fin_cases i <;> decide +kernel
  intro f
  have hp (i j : Fin 13) := literal_pair_pilot_row0 i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hp, pairPilotN, ← Nat.cast_mul, ← Nat.cast_sum]
  rw [← ZMod.natCast_mod, hnum]
  rfl

#print axioms pairPilot_annihilation_row0
end RectangularH3.LowDeficit.BAND
