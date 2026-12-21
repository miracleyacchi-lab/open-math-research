import BandLowerPrefix1828
import BandRows24To261703
import BandRows26To281703
import BandRows28To301759
import BandRows30To321703
import BandRows32To341703
import BandRows34To361703
import BandRows36To381703
namespace RectangularH3.BandCoordinate.Mixed1522
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
theorem rowsLower24to38_1828 (r : Fin 120) (hlo : 24 ≤ r.val) (hhi : r.val < 38) :
    rowLowerChecked1828 r := by
  by_cases h26 : r.val < 26
  · let q : Fin 2 := ⟨r.val-24,by omega⟩
    have he : Rows24v1703.liftRow q = r := by
      apply Fin.ext; change 24+(r.val-24) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows24v1703.all_rows q)
  by_cases h28 : r.val < 28
  · let q : Fin 2 := ⟨r.val-26,by omega⟩
    have he : Rows26v1703.liftRow q = r := by
      apply Fin.ext; change 26+(r.val-26) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows26v1703.all_rows q)
  by_cases h30 : r.val < 30
  · let q : Fin 2 := ⟨r.val-28,by omega⟩
    have he : Rows28v1759.liftRow q = r := by
      apply Fin.ext; change 28+(r.val-28) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows28v1759.all_rows q)
  by_cases h32 : r.val < 32
  · let q : Fin 2 := ⟨r.val-30,by omega⟩
    have he : Rows30v1703.liftRow q = r := by
      apply Fin.ext; change 30+(r.val-30) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows30v1703.all_rows q)
  by_cases h34 : r.val < 34
  · let q : Fin 2 := ⟨r.val-32,by omega⟩
    have he : Rows32v1703.liftRow q = r := by
      apply Fin.ext; change 32+(r.val-32) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows32v1703.all_rows q)
  by_cases h36 : r.val < 36
  · let q : Fin 2 := ⟨r.val-34,by omega⟩
    have he : Rows34v1703.liftRow q = r := by
      apply Fin.ext; change 34+(r.val-34) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows34v1703.all_rows q)
  let q : Fin 2 := ⟨r.val-36,by omega⟩
  have he : Rows36v1703.liftRow q = r := by
    apply Fin.ext; change 36+(r.val-36) = r.val; omega
  simpa only [he] using row_lower_of_full1828 (Rows36v1703.all_rows q)

#print axioms rowsLower24to38_1828
end RectangularH3.BandCoordinate.Mixed1522
