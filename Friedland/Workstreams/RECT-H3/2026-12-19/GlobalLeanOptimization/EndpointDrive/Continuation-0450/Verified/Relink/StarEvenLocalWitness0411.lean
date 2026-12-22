import StarEvenLocalWords000411
import StarEvenLocalWords010411
import StarEvenLocalWords020411
import StarEvenLocalWords030411
import StarEvenLocalWords040411
import StarEvenLocalWords050411
import StarEvenLocalWords060411
import StarEvenLocalWords070411
import StarEvenLocalWords080411
import StarEvenLocalWords090411
import StarEvenLocalWords100411
import StarEvenLocalWords110411
import StarEvenLocalWords120411
import StarEvenLocalRows000411
import StarEvenLocalRows010411
import StarEvenLocalRows020411
import StarEvenLocalRows030411
import StarRangeJoin0450
namespace RectangularH3.StarBlocks0338.EvenLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem all_words (u : Fin 598) : W.at u=pack 8192 190 (entry R u) := by
  have hu:=u.isLt
  by_cases h0 : u.val<48
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 0 48 (by omega) (by omega) words_00
  by_cases h1 : u.val<96
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 48 48 (by omega) (by omega) words_01
  by_cases h2 : u.val<144
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 96 48 (by omega) (by omega) words_02
  by_cases h3 : u.val<192
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 144 48 (by omega) (by omega) words_03
  by_cases h4 : u.val<240
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 192 48 (by omega) (by omega) words_04
  by_cases h5 : u.val<288
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 240 48 (by omega) (by omega) words_05
  by_cases h6 : u.val<336
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 288 48 (by omega) (by omega) words_06
  by_cases h7 : u.val<384
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 336 48 (by omega) (by omega) words_07
  by_cases h8 : u.val<432
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 384 48 (by omega) (by omega) words_08
  by_cases h9 : u.val<480
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 432 48 (by omega) (by omega) words_09
  by_cases h10 : u.val<528
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 480 48 (by omega) (by omega) words_10
  by_cases h11 : u.val<576
  · exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 528 48 (by omega) (by omega) words_11
  exact rangeNat_get (fun t => W.at t=pack 8192 190 (entry R t)) u.val 576 22 (by omega) (by omega) words_12
theorem all_rows (u : Fin 190) : projCheck (r:=23) row X Y Z W Q u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<48
  · exact rangeFin_get (fun t => projCheck (r:=23) row X Y Z W Q t=true) u 0 48 (by decide) (by omega) (by omega) rows_00
  by_cases h1 : u.val<96
  · exact rangeFin_get (fun t => projCheck (r:=23) row X Y Z W Q t=true) u 48 48 (by decide) (by omega) (by omega) rows_01
  by_cases h2 : u.val<144
  · exact rangeFin_get (fun t => projCheck (r:=23) row X Y Z W Q t=true) u 96 48 (by decide) (by omega) (by omega) rows_02
  exact rangeFin_get (fun t => projCheck (r:=23) row X Y Z W Q t=true) u 144 46 (by decide) (by omega) (by omega) rows_03
theorem complex_witness : Function.Surjective ((tangentMatrix (fun t : Fin 23 => fun i : Fin 5 => (fx X t i : ℂ)) (fun t : Fin 23 => fun j : Fin 10 => (fx Y t j : ℂ)) (fun t : Fin 23 => fun j : Fin 11 => (fx Z t j : ℂ))).submatrix row id).mulVec :=
  complex_surj_proj_sparse (by decide) row X Y Z R W Q all_words all_rows

#print axioms complex_witness
end RectangularH3.StarBlocks0338.EvenLocal
