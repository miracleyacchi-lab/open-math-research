import BandLowerPrefix1828
import BandRows88To901703
import BandRows90To921703
import BandRows92To941703
import BandRows94To961703
import BandRows96To981703
import BandRows98To1001703
import BandRows100To1021703
import BandRows102To1041703
namespace RectangularH3.BandCoordinate.Mixed1522
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
theorem rowsLower88to104_1828 (r : Fin 120) (hlo : 88 ≤ r.val) (hhi : r.val < 104) :
    rowLowerChecked1828 r := by
  by_cases h90 : r.val < 90
  · let q : Fin 2 := ⟨r.val-88,by omega⟩
    have he : Rows88v1703.liftRow q = r := by
      apply Fin.ext; change 88+(r.val-88) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows88v1703.all_rows q)
  by_cases h92 : r.val < 92
  · let q : Fin 2 := ⟨r.val-90,by omega⟩
    have he : Rows90v1703.liftRow q = r := by
      apply Fin.ext; change 90+(r.val-90) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows90v1703.all_rows q)
  by_cases h94 : r.val < 94
  · let q : Fin 2 := ⟨r.val-92,by omega⟩
    have he : Rows92v1703.liftRow q = r := by
      apply Fin.ext; change 92+(r.val-92) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows92v1703.all_rows q)
  by_cases h96 : r.val < 96
  · let q : Fin 2 := ⟨r.val-94,by omega⟩
    have he : Rows94v1703.liftRow q = r := by
      apply Fin.ext; change 94+(r.val-94) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows94v1703.all_rows q)
  by_cases h98 : r.val < 98
  · let q : Fin 2 := ⟨r.val-96,by omega⟩
    have he : Rows96v1703.liftRow q = r := by
      apply Fin.ext; change 96+(r.val-96) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows96v1703.all_rows q)
  by_cases h100 : r.val < 100
  · let q : Fin 2 := ⟨r.val-98,by omega⟩
    have he : Rows98v1703.liftRow q = r := by
      apply Fin.ext; change 98+(r.val-98) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows98v1703.all_rows q)
  by_cases h102 : r.val < 102
  · let q : Fin 2 := ⟨r.val-100,by omega⟩
    have he : Rows100v1703.liftRow q = r := by
      apply Fin.ext; change 100+(r.val-100) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows100v1703.all_rows q)
  let q : Fin 2 := ⟨r.val-102,by omega⟩
  have he : Rows102v1703.liftRow q = r := by
    apply Fin.ext; change 102+(r.val-102) = r.val; omega
  simpa only [he] using row_lower_of_full1828 (Rows102v1703.all_rows q)

#print axioms rowsLower88to104_1828
end RectangularH3.BandCoordinate.Mixed1522
