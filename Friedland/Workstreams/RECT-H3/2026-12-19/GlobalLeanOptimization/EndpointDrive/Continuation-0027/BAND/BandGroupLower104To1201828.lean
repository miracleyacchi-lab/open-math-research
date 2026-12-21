import BandLowerPrefix1828
import BandRows104To1061703
import BandRows106To1081703
import BandRows108To1101703
import BandRows110To1121703
import BandRows112To1141703
import BandRows114To1161703
import BandRows116To1181703
import BandRows118To1201703
namespace RectangularH3.BandCoordinate.Mixed1522
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
theorem rowsLower104to120_1828 (r : Fin 120) (hlo : 104 ≤ r.val) (_hhi : r.val < 120) :
    rowLowerChecked1828 r := by
  by_cases h106 : r.val < 106
  · let q : Fin 2 := ⟨r.val-104,by omega⟩
    have he : Rows104v1703.liftRow q = r := by
      apply Fin.ext; change 104+(r.val-104) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows104v1703.all_rows q)
  by_cases h108 : r.val < 108
  · let q : Fin 2 := ⟨r.val-106,by omega⟩
    have he : Rows106v1703.liftRow q = r := by
      apply Fin.ext; change 106+(r.val-106) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows106v1703.all_rows q)
  by_cases h110 : r.val < 110
  · let q : Fin 2 := ⟨r.val-108,by omega⟩
    have he : Rows108v1703.liftRow q = r := by
      apply Fin.ext; change 108+(r.val-108) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows108v1703.all_rows q)
  by_cases h112 : r.val < 112
  · let q : Fin 2 := ⟨r.val-110,by omega⟩
    have he : Rows110v1703.liftRow q = r := by
      apply Fin.ext; change 110+(r.val-110) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows110v1703.all_rows q)
  by_cases h114 : r.val < 114
  · let q : Fin 2 := ⟨r.val-112,by omega⟩
    have he : Rows112v1703.liftRow q = r := by
      apply Fin.ext; change 112+(r.val-112) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows112v1703.all_rows q)
  by_cases h116 : r.val < 116
  · let q : Fin 2 := ⟨r.val-114,by omega⟩
    have he : Rows114v1703.liftRow q = r := by
      apply Fin.ext; change 114+(r.val-114) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows114v1703.all_rows q)
  by_cases h118 : r.val < 118
  · let q : Fin 2 := ⟨r.val-116,by omega⟩
    have he : Rows116v1703.liftRow q = r := by
      apply Fin.ext; change 116+(r.val-116) = r.val; omega
    simpa only [he] using row_lower_of_full1828 (Rows116v1703.all_rows q)
  let q : Fin 2 := ⟨r.val-118,by omega⟩
  have he : Rows118v1703.liftRow q = r := by
    apply Fin.ext; change 118+(r.val-118) = r.val; omega
  simpa only [he] using row_lower_of_full1828 (Rows118v1703.all_rows q)

#print axioms rowsLower104to120_1828
end RectangularH3.BandCoordinate.Mixed1522
