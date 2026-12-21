import BandWindow0PhysicalRow8Col11015
import BandWindow0PhysicalRow8Cols2To41015
import BandWindow0PhysicalRow8Cols5To71015
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

theorem win0_actual_row8_prefix8_1015 (j : Fin 8) :
    win0Physical win0K 8 (Fin.castLE (by decide : 8≤30) j) =
      win0A 8 (Fin.castLE (by decide : 8≤30) j) := by
  fin_cases j
  · exact win0_physical_row8_col0
  · exact win0_actual_row8_col1_1015
  · exact win0_actual_row8_col2_1015
  · exact win0_actual_row8_col3_1015
  · exact win0_actual_row8_col4_1015
  · exact win0_actual_row8_col5_1015
  · exact win0_actual_row8_col6_1015
  · exact win0_actual_row8_col7_1015

/-- After these seven new readbacks, exactly 412 coefficients remain to
supply the full physical matrix identity over the known scope. -/
def Win0RemainingAfterPrefix8_1015 (i : Fin 24) (j : Fin 30) : Prop :=
  (i = 8 ∧ 8 ≤ j.val) ∨ i = 9 ∨ 12 ≤ i.val

theorem win0_hA_iff_after_prefix8_1015 :
    win0Physical win0K=win0A ↔
      ∀ i j, Win0RemainingAfterPrefix8_1015 i j →
        win0Physical win0K i j=win0A i j := by
  constructor
  · intro h i j _
    rw [h]
  · intro h
    apply win0_hA_iff_remaining1015.mpr
    intro i j hr
    rcases hr with ⟨rfl,_⟩ | r9 | r12
    · by_cases hj : j.val < 8
      · exact win0_actual_row8_prefix8_1015 ⟨j.val,hj⟩
      · exact h 8 j (Or.inl ⟨rfl,by omega⟩)
    · exact h i j (Or.inr (Or.inl r9))
    · exact h i j (Or.inr (Or.inr r12))

#print axioms win0_actual_row8_prefix8_1015
#print axioms win0_hA_iff_after_prefix8_1015
end RectangularH3.LowDeficit.BAND
