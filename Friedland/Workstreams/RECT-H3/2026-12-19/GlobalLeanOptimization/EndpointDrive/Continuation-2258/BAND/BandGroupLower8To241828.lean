import BandLowerPrefix1828
import BandRows8To101703
import BandRows10To121703
import BandRows12To141703
import BandRows14To161703
import BandRows16To181703
import BandRows18To201703
import BandRows20To221703
import BandRows22To241703
namespace RectangularH3.BandCoordinate.Mixed1522
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
theorem rowsLower8to24_1828 (r : Fin 120) (hlo : 8 ≤ r.val) (hhi : r.val < 24) :
    rowLowerChecked1828 r := by
  by_cases h10 : r.val < 10
  · let q : Fin 2 := ⟨r.val-8,by omega⟩
    have he : Rows8v1703.liftRow q = r := by
      apply Fin.ext; change 8+(r.val-8) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows8v1703.all_rows q)
  by_cases h12 : r.val < 12
  · let q : Fin 2 := ⟨r.val-10,by omega⟩
    have he : Rows10v1703.liftRow q = r := by
      apply Fin.ext; change 10+(r.val-10) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows10v1703.all_rows q)
  by_cases h14 : r.val < 14
  · let q : Fin 2 := ⟨r.val-12,by omega⟩
    have he : Rows12v1703.liftRow q = r := by
      apply Fin.ext; change 12+(r.val-12) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows12v1703.all_rows q)
  by_cases h16 : r.val < 16
  · let q : Fin 2 := ⟨r.val-14,by omega⟩
    have he : Rows14v1703.liftRow q = r := by
      apply Fin.ext; change 14+(r.val-14) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows14v1703.all_rows q)
  by_cases h18 : r.val < 18
  · let q : Fin 2 := ⟨r.val-16,by omega⟩
    have he : Rows16v1703.liftRow q = r := by
      apply Fin.ext; change 16+(r.val-16) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows16v1703.all_rows q)
  by_cases h20 : r.val < 20
  · let q : Fin 2 := ⟨r.val-18,by omega⟩
    have he : Rows18v1703.liftRow q = r := by
      apply Fin.ext; change 18+(r.val-18) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows18v1703.all_rows q)
  by_cases h22 : r.val < 22
  · let q : Fin 2 := ⟨r.val-20,by omega⟩
    have he : Rows20v1703.liftRow q = r := by
      apply Fin.ext; change 20+(r.val-20) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows20v1703.all_rows q)
  let q : Fin 2 := ⟨r.val-22,by omega⟩
  have he : Rows22v1703.liftRow q = r := by
    apply Fin.ext; change 22+(r.val-22) = r.val; omega
  simpa only [he] using row_lower_of_full1828 (Rows22v1703.all_rows q)

#print axioms rowsLower8to24_1828
end RectangularH3.BandCoordinate.Mixed1522
