import BandLowerPrefix1828
import BandLowerRows48To501828
import BandLowerRows50To521828
import BandLowerRows52To541828
import BandLowerRows54To561828
import BandLowerRows56To581828
import BandLowerRows58To601920
namespace RectangularH3.BandCoordinate.Mixed1522
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
theorem rowsLower48to60_1920 (r : Fin 120) (hlo : 48 ≤ r.val) (hhi : r.val < 60) :
    rowLowerChecked1828 r := by
  by_cases h50 : r.val < 50
  · let q : Fin 2 := ⟨r.val-48,by omega⟩
    have he : LowerRows48v1828.liftRow q = r := by
      apply Fin.ext; change 48+(r.val-48) = r.val; omega
    simpa only [he] using LowerRows48v1828.all_rows q
  by_cases h52 : r.val < 52
  · let q : Fin 2 := ⟨r.val-50,by omega⟩
    have he : LowerRows50v1828.liftRow q = r := by
      apply Fin.ext; change 50+(r.val-50) = r.val; omega
    simpa only [he] using LowerRows50v1828.all_rows q
  by_cases h54 : r.val < 54
  · let q : Fin 2 := ⟨r.val-52,by omega⟩
    have he : LowerRows52v1828.liftRow q = r := by
      apply Fin.ext; change 52+(r.val-52) = r.val; omega
    simpa only [he] using LowerRows52v1828.all_rows q
  by_cases h56 : r.val < 56
  · let q : Fin 2 := ⟨r.val-54,by omega⟩
    have he : LowerRows54v1828.liftRow q = r := by
      apply Fin.ext; change 54+(r.val-54) = r.val; omega
    simpa only [he] using LowerRows54v1828.all_rows q
  by_cases h58 : r.val < 58
  · let q : Fin 2 := ⟨r.val-56,by omega⟩
    have he : LowerRows56v1828.liftRow q = r := by
      apply Fin.ext; change 56+(r.val-56) = r.val; omega
    simpa only [he] using LowerRows56v1828.all_rows q
  let q : Fin 2 := ⟨r.val-58,by omega⟩
  have he : LowerRows58v1920.liftRow q = r := by
    apply Fin.ext; change 58+(r.val-58) = r.val; omega
  simpa only [he] using LowerRows58v1920.all_rows q

#print axioms rowsLower48to60_1920
end RectangularH3.BandCoordinate.Mixed1522
