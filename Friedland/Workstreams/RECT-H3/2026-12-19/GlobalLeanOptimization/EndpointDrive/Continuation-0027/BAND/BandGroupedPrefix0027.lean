import BandLowerPrefix1828
import BandRowGroup0To81703
import BandRows8To101703
import BandRows10To121703
import BandRows12To141703
import BandRows14To161703
import BandRows16To181703
import BandRows18To201703
import BandRows20To221703
import BandRows22To241703
import BandRows24To261703
import BandRows26To281703
import BandRows28To301759
import BandRows30To321703
import BandRows32To341703
import BandRows34To361703
import BandRows36To381703
import BandRows38To401703
import BandRows40To421703
import BandLowerRows42To441828
import BandLowerRows44To461828
import BandLowerRows46To481854
import BandLowerRows48To501828
import BandLowerRows50To521828
import BandLowerRows52To541828
import BandLowerRows54To561828
import BandLowerRows56To581828
import BandLowerRows58To601920
import BandRows60To621703
import BandRows62To641703
import BandRows64To661703
import BandRows66To681703
import BandRows68To701703
import BandRows70To721703
import BandRows72To741703
import BandRows74To761703
import BandRows76To781703
import BandRows78To801703
import BandRows80To821703
import BandRows82To841703
import BandRows84To861703
import BandRows86To881703
import BandRows88To901703
import BandRows90To921703
import BandRows92To941703
import BandRows94To961703
import BandRows96To981703
import BandRows98To1001703
import BandRows100To1021703
import BandRows102To1041703

namespace RectangularH3.BandCoordinate.Mixed1522
theorem rowsLower0to8_1828 (r : Fin 120) (h : r.val < 8) : rowLowerChecked1828 r :=
  row_lower_of_full1828 (rows_0_8_1703 r h)
#print axioms rowsLower0to8_1828
end RectangularH3.BandCoordinate.Mixed1522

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
