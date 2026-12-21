import BandLowerPrefix1828
import BandRows72To741703
import BandRows74To761703
import BandRows76To781703
import BandRows78To801703
import BandRows80To821703
import BandRows82To841703
import BandRows84To861703
import BandRows86To881703
namespace RectangularH3.BandCoordinate.Mixed1522
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
theorem rowsLower72to88_1828 (r : Fin 120) (hlo : 72 ≤ r.val) (hhi : r.val < 88) :
    rowLowerChecked1828 r := by
  by_cases h74 : r.val < 74
  · let q : Fin 2 := ⟨r.val-72,by omega⟩
    have he : Rows72v1703.liftRow q = r := by
      apply Fin.ext; change 72+(r.val-72) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows72v1703.all_rows q)
  by_cases h76 : r.val < 76
  · let q : Fin 2 := ⟨r.val-74,by omega⟩
    have he : Rows74v1703.liftRow q = r := by
      apply Fin.ext; change 74+(r.val-74) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows74v1703.all_rows q)
  by_cases h78 : r.val < 78
  · let q : Fin 2 := ⟨r.val-76,by omega⟩
    have he : Rows76v1703.liftRow q = r := by
      apply Fin.ext; change 76+(r.val-76) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows76v1703.all_rows q)
  by_cases h80 : r.val < 80
  · let q : Fin 2 := ⟨r.val-78,by omega⟩
    have he : Rows78v1703.liftRow q = r := by
      apply Fin.ext; change 78+(r.val-78) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows78v1703.all_rows q)
  by_cases h82 : r.val < 82
  · let q : Fin 2 := ⟨r.val-80,by omega⟩
    have he : Rows80v1703.liftRow q = r := by
      apply Fin.ext; change 80+(r.val-80) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows80v1703.all_rows q)
  by_cases h84 : r.val < 84
  · let q : Fin 2 := ⟨r.val-82,by omega⟩
    have he : Rows82v1703.liftRow q = r := by
      apply Fin.ext; change 82+(r.val-82) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows82v1703.all_rows q)
  by_cases h86 : r.val < 86
  · let q : Fin 2 := ⟨r.val-84,by omega⟩
    have he : Rows84v1703.liftRow q = r := by
      apply Fin.ext; change 84+(r.val-84) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows84v1703.all_rows q)
  let q : Fin 2 := ⟨r.val-86,by omega⟩
  have he : Rows86v1703.liftRow q = r := by
    apply Fin.ext; change 86+(r.val-86) = r.val; omega
  simpa only [he] using row_lower_of_full1828 (Rows86v1703.all_rows q)

#print axioms rowsLower72to88_1828
end RectangularH3.BandCoordinate.Mixed1522
