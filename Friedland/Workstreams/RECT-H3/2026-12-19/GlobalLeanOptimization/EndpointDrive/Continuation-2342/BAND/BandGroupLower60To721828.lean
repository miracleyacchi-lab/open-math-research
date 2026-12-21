import BandLowerPrefix1828
import BandRows60To621703
import BandRows62To641703
import BandRows64To661703
import BandRows66To681703
import BandRows68To701703
import BandRows70To721703
namespace RectangularH3.BandCoordinate.Mixed1522
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
theorem rowsLower60to72_1828 (r : Fin 120) (hlo : 60 ≤ r.val) (hhi : r.val < 72) :
    rowLowerChecked1828 r := by
  by_cases h62 : r.val < 62
  · let q : Fin 2 := ⟨r.val-60,by omega⟩
    have he : Rows60v1703.liftRow q = r := by
      apply Fin.ext; change 60+(r.val-60) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows60v1703.all_rows q)
  by_cases h64 : r.val < 64
  · let q : Fin 2 := ⟨r.val-62,by omega⟩
    have he : Rows62v1703.liftRow q = r := by
      apply Fin.ext; change 62+(r.val-62) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows62v1703.all_rows q)
  by_cases h66 : r.val < 66
  · let q : Fin 2 := ⟨r.val-64,by omega⟩
    have he : Rows64v1703.liftRow q = r := by
      apply Fin.ext; change 64+(r.val-64) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows64v1703.all_rows q)
  by_cases h68 : r.val < 68
  · let q : Fin 2 := ⟨r.val-66,by omega⟩
    have he : Rows66v1703.liftRow q = r := by
      apply Fin.ext; change 66+(r.val-66) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows66v1703.all_rows q)
  by_cases h70 : r.val < 70
  · let q : Fin 2 := ⟨r.val-68,by omega⟩
    have he : Rows68v1703.liftRow q = r := by
      apply Fin.ext; change 68+(r.val-68) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows68v1703.all_rows q)
  let q : Fin 2 := ⟨r.val-70,by omega⟩
  have he : Rows70v1703.liftRow q = r := by
    apply Fin.ext; change 70+(r.val-70) = r.val; omega
  simpa only [he] using row_lower_of_full1828 (Rows70v1703.all_rows q)

#print axioms rowsLower60to72_1828
end RectangularH3.BandCoordinate.Mixed1522
