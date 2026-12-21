import BandLowerPrefix1828
import BandRows38To401703
import BandRows40To421703
import BandLowerRows42To441828
import BandLowerRows44To461828
import BandLowerRows46To481854
namespace RectangularH3.BandCoordinate.Mixed1522
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
theorem rowsLower38to48_1854 (r : Fin 120) (hlo : 38 ≤ r.val) (hhi : r.val < 48) :
    rowLowerChecked1828 r := by
  by_cases h40 : r.val < 40
  · let q : Fin 2 := ⟨r.val-38,by omega⟩
    have he : Rows38v1703.liftRow q = r := by
      apply Fin.ext; change 38+(r.val-38) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows38v1703.all_rows q)
  by_cases h42 : r.val < 42
  · let q : Fin 2 := ⟨r.val-40,by omega⟩
    have he : Rows40v1703.liftRow q = r := by
      apply Fin.ext; change 40+(r.val-40) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows40v1703.all_rows q)
  by_cases h44 : r.val < 44
  · let q : Fin 2 := ⟨r.val-42,by omega⟩
    have he : LowerRows42v1828.liftRow q = r := by
      apply Fin.ext; change 42+(r.val-42) = r.val; omega
    simpa only [he] using LowerRows42v1828.all_rows q
  by_cases h46 : r.val < 46
  · let q : Fin 2 := ⟨r.val-44,by omega⟩
    have he : LowerRows44v1828.liftRow q = r := by
      apply Fin.ext; change 44+(r.val-44) = r.val; omega
    simpa only [he] using LowerRows44v1828.all_rows q
  let q : Fin 2 := ⟨r.val-46,by omega⟩
  have he : LowerRows46v1854.liftRow q = r := by
    apply Fin.ext; change 46+(r.val-46) = r.val; omega
  simpa only [he] using LowerRows46v1854.all_rows q

#print axioms rowsLower38to48_1854
end RectangularH3.BandCoordinate.Mixed1522
