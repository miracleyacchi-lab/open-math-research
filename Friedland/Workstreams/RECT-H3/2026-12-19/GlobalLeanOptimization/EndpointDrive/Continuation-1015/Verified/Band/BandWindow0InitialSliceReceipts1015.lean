import BandLiteralSliceBinding0941
import BandWindow0InitialSlice0Row0
import BandWindow0InitialSlice0Row1
import BandWindow0InitialSlice1Row0
import BandWindow0InitialSlice1Row1
import BandWindow0InitialSlice2Row0
import BandWindow0InitialSlice2Row1
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

/-- The old initial slice has the actual mark used by the current carry. -/
theorem win0_initial_slice_same_actual1015 (s : Fin 3) :
    win0SlicePhysical s =
      pilotLiteralSlicePhysical0941 (Fin.castLE (by decide : 3≤95) s) := rfl

/-- Existing rows 0 and 1 of each initial slice, transported to the exact
hK0 consumer. Proofs of the numeric entries are imported and not rerun. -/
theorem win0_initial_slice_receipted_rows1015 (s : Fin 3) (r : Fin 2) :
    (∀ f : Fin 34,
      pilotLiteralSlicePhysical0941 (Fin.castLE (by decide : 3≤95) s)
        (Fin.castLE (by decide : 2≤24) r) f =
      win0SliceA s (Fin.castLE (by decide : 2≤24) r) f) ∧
    (∀ j : Fin 10,
      (win0SliceA s * win0K s) (Fin.castLE (by decide : 2≤24) r) j = 0) ∧
    (∀ j : Fin 24,
      (win0SliceL s * win0SliceA s) (Fin.castLE (by decide : 2≤24) r)
        (win0SliceSplit (.inl j)) =
      (1 : Matrix (Fin 24) (Fin 24) (ZMod 1009)) (Fin.castLE (by decide : 2≤24) r) j) := by
  rw [←win0_initial_slice_same_actual1015]
  fin_cases s <;> fin_cases r
  · exact ⟨win0_slice0_actual_row0,win0_slice0_AN_row0,win0_slice0_LA_row0⟩
  · exact ⟨win0_slice0_actual_row1,win0_slice0_AN_row1,win0_slice0_LA_row1⟩
  · exact ⟨win0_slice1_actual_row0,win0_slice1_AN_row0,win0_slice1_LA_row0⟩
  · exact ⟨win0_slice1_actual_row1,win0_slice1_AN_row1,win0_slice1_LA_row1⟩
  · exact ⟨win0_slice2_actual_row0,win0_slice2_AN_row0,win0_slice2_LA_row0⟩
  · exact ⟨win0_slice2_actual_row1,win0_slice2_AN_row1,win0_slice2_LA_row1⟩

#print axioms win0_initial_slice_same_actual1015
#print axioms win0_initial_slice_receipted_rows1015
end RectangularH3.LowDeficit.BAND
