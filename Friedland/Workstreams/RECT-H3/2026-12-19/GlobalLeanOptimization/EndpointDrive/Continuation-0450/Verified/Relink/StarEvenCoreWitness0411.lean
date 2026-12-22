import StarEvenCoreWords000411
import StarEvenCoreWords010411
import StarEvenCoreWords020411
import StarEvenCoreWords030411
import StarEvenCoreWords040411
import StarEvenCoreWords050411
import StarEvenCoreWords060411
import StarEvenCoreWords070411
import StarEvenCoreWords080411
import StarEvenCoreRows000411
import StarEvenCoreRows010411
import StarEvenCoreRows020411
import StarEvenCoreRows030411
import StarEvenCoreRows040411
import StarEvenCoreRows050411
import StarEvenCoreRows060411
import StarEvenCoreRows070411
import StarRangeJoin0450
namespace RectangularH3.StarBlocks0338.EvenCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem all_words (u : Fin 396) : W.at u=pack 8192 360 (entry R u) := by
  have hu:=u.isLt
  by_cases h0 : u.val<48
  · exact rangeNat_get (fun t => W.at t=pack 8192 360 (entry R t)) u.val 0 48 (by omega) (by omega) words_00
  by_cases h1 : u.val<96
  · exact rangeNat_get (fun t => W.at t=pack 8192 360 (entry R t)) u.val 48 48 (by omega) (by omega) words_01
  by_cases h2 : u.val<144
  · exact rangeNat_get (fun t => W.at t=pack 8192 360 (entry R t)) u.val 96 48 (by omega) (by omega) words_02
  by_cases h3 : u.val<192
  · exact rangeNat_get (fun t => W.at t=pack 8192 360 (entry R t)) u.val 144 48 (by omega) (by omega) words_03
  by_cases h4 : u.val<240
  · exact rangeNat_get (fun t => W.at t=pack 8192 360 (entry R t)) u.val 192 48 (by omega) (by omega) words_04
  by_cases h5 : u.val<288
  · exact rangeNat_get (fun t => W.at t=pack 8192 360 (entry R t)) u.val 240 48 (by omega) (by omega) words_05
  by_cases h6 : u.val<336
  · exact rangeNat_get (fun t => W.at t=pack 8192 360 (entry R t)) u.val 288 48 (by omega) (by omega) words_06
  by_cases h7 : u.val<384
  · exact rangeNat_get (fun t => W.at t=pack 8192 360 (entry R t)) u.val 336 48 (by omega) (by omega) words_07
  exact rangeNat_get (fun t => W.at t=pack 8192 360 (entry R t)) u.val 384 12 (by omega) (by omega) words_08
theorem all_rows (u : Fin 360) : projCheck (r:=18) row X Y Z W Q u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<48
  · exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) u 0 48 (by decide) (by omega) (by omega) rows_00
  by_cases h1 : u.val<96
  · exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) u 48 48 (by decide) (by omega) (by omega) rows_01
  by_cases h2 : u.val<144
  · exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) u 96 48 (by decide) (by omega) (by omega) rows_02
  by_cases h3 : u.val<192
  · exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) u 144 48 (by decide) (by omega) (by omega) rows_03
  by_cases h4 : u.val<240
  · exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) u 192 48 (by decide) (by omega) (by omega) rows_04
  by_cases h5 : u.val<288
  · exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) u 240 48 (by decide) (by omega) (by omega) rows_05
  by_cases h6 : u.val<336
  · exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) u 288 48 (by decide) (by omega) (by omega) rows_06
  exact rangeFin_get (fun t => projCheck (r:=18) row X Y Z W Q t=true) u 336 24 (by decide) (by omega) (by omega) rows_07
theorem complex_witness : Function.Surjective ((tangentMatrix (fun t : Fin 18 => fun i : Fin 5 => (fx X t i : ℂ)) (fun t : Fin 18 => fun j : Fin 8 => (fx Y t j : ℂ)) (fun t : Fin 18 => fun j : Fin 9 => (fx Z t j : ℂ))).submatrix row id).mulVec :=
  complex_surj_proj_sparse (by decide) row X Y Z R W Q all_words all_rows

#print axioms complex_witness
end RectangularH3.StarBlocks0338.EvenCore
