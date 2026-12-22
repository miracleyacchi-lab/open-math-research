import StarGapTwoLocalWords000534
import StarGapTwoLocalWords010534
import StarGapTwoLocalWords020534
import StarGapTwoLocalWords030534
import StarGapTwoLocalWords040534
import StarGapTwoLocalWords050534
import StarGapTwoLocalWords060534
import StarGapTwoLocalWords070534
import StarGapTwoLocalRows000534
import StarGapTwoLocalRows010534
import StarGapTwoLocalRows020534
import StarRangeJoin0450
namespace RectangularH3.StarBlocks0338.GapTwoLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem all_words (u : Fin 357) : W.at u=pack 8192 140 (entry R u) := by
  have hu:=u.isLt
  by_cases h0 : u.val<48
  · exact rangeNat_get (fun t => W.at t=pack 8192 140 (entry R t)) u.val 0 48 (by omega) (by omega) words_00
  by_cases h1 : u.val<96
  · exact rangeNat_get (fun t => W.at t=pack 8192 140 (entry R t)) u.val 48 48 (by omega) (by omega) words_01
  by_cases h2 : u.val<144
  · exact rangeNat_get (fun t => W.at t=pack 8192 140 (entry R t)) u.val 96 48 (by omega) (by omega) words_02
  by_cases h3 : u.val<192
  · exact rangeNat_get (fun t => W.at t=pack 8192 140 (entry R t)) u.val 144 48 (by omega) (by omega) words_03
  by_cases h4 : u.val<240
  · exact rangeNat_get (fun t => W.at t=pack 8192 140 (entry R t)) u.val 192 48 (by omega) (by omega) words_04
  by_cases h5 : u.val<288
  · exact rangeNat_get (fun t => W.at t=pack 8192 140 (entry R t)) u.val 240 48 (by omega) (by omega) words_05
  by_cases h6 : u.val<336
  · exact rangeNat_get (fun t => W.at t=pack 8192 140 (entry R t)) u.val 288 48 (by omega) (by omega) words_06
  exact rangeNat_get (fun t => W.at t=pack 8192 140 (entry R t)) u.val 336 21 (by omega) (by omega) words_07
theorem all_rows (u : Fin 140) : projCheck (r:=17) row X Y Z W Q u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<48
  · exact rangeFin_get (fun t => projCheck (r:=17) row X Y Z W Q t=true) u 0 48 (by decide) (by omega) (by omega) rows_00
  by_cases h1 : u.val<96
  · exact rangeFin_get (fun t => projCheck (r:=17) row X Y Z W Q t=true) u 48 48 (by decide) (by omega) (by omega) rows_01
  exact rangeFin_get (fun t => projCheck (r:=17) row X Y Z W Q t=true) u 96 44 (by decide) (by omega) (by omega) rows_02
theorem complex_witness : Function.Surjective ((tangentMatrix (fun t : Fin 17 => fun i : Fin 5 => (fx X t i : ℂ)) (fun t : Fin 17 => fun j : Fin 7 => (fx Y t j : ℂ)) (fun t : Fin 17 => fun k : Fin 9 => (fx Z t k : ℂ))).submatrix row id).mulVec :=
  complex_surj_proj_sparse (by decide) row X Y Z R W Q all_words all_rows

#print axioms complex_witness
end RectangularH3.StarBlocks0338.GapTwoLocal
