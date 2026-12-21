import D8W0PhysicalColumn1331
import D8W0Spaced1331
import D8W0Fresh1312
import D8W0SavedQN1331

namespace RectangularH3.LowDeficit.BAND.D8Terminal
open Matrix D8WidePair1139
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
private abbrev cap := case3aD8Cap1104
private abbrev ss0 : introduced (c:=375) cap 0 := ⟨0,by decide⟩
private abbrev ss1 : introduced (c:=375) cap 0 := ⟨1,by decide⟩

private def qcol0 (j : Fin 8) : Fin 49 := ⟨j.val,by have := j.isLt; omega⟩
private def qcol1 (j : Fin 8) : Fin 49 := ⟨8+j.val,by have := j.isLt; omega⟩
private theorem rec0 : ∀ j : Fin 8, window0SavedRow0Slice0_1312 j =
    D8W0SavedQN1331.A 0 (qcol0 j) := by decide +kernel
private theorem rec1 : ∀ j : Fin 8, window0SavedRow0Slice1_1331 j =
    D8W0SavedQN1331.A 0 (qcol1 j) := by decide +kernel

/-- Exact readbacks of the first two physical W0 column tiles, using the same
test function that the one-sided endpoint consumes. -/
theorem w0_test_row0_first_two_tiles1331 (j : Fin 8) :
  (case3aD8Test1104 pairBasis 0
    (bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
      (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0)
      (w0Column1331 ss0 j)) 0 = (D8W0SavedQN1331.A 0 (qcol0 j) : F)) ∧
  (case3aD8Test1104 pairBasis 0
    (bandPreRead1104 cap archiveDim1248 0 archiveFresh1248
      (bandAllRead1104 cap archiveDim1248 archiveFresh1248 archiveBank1248 0)
      (w0Column1331 ss1 j)) 0 = (D8W0SavedQN1331.A 0 (qcol1 j) : F)) :=
  ⟨(w0_test_eq_weighted_column1331 ss0 j 0).trans ((w0_physical_row0_slice0_tile1312 j).trans (congrArg (fun x : Nat => (x:F)) (rec0 j))),
   (w0_test_eq_weighted_column1331 ss1 j 0).trans ((w0_physical_row0_slice1_spaced1331 j).trans (congrArg (fun x : Nat => (x:F)) (rec1 j)))⟩

#print axioms w0_test_row0_first_two_tiles1331
end RectangularH3.LowDeficit.BAND.D8Terminal
