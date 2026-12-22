import StarGapTwoCoreWords000534
import StarGapTwoCoreWords010534
import StarGapTwoCoreWords020534
import StarGapTwoCoreWords030534
import StarGapTwoCoreWords040534
import StarGapTwoCoreRows000534
import StarGapTwoCoreRows010534
import StarGapTwoCoreRows020534
import StarGapTwoCoreRows030534
import StarRangeJoin0450
namespace RectangularH3.StarBlocks0338.GapTwoCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem all_words (u : Fin 204) : W.at u=pack 8192 175 (entry R u) := by
  have hu:=u.isLt
  by_cases h0 : u.val<48
  · exact rangeNat_get (fun t => W.at t=pack 8192 175 (entry R t)) u.val 0 48 (by omega) (by omega) words_00
  by_cases h1 : u.val<96
  · exact rangeNat_get (fun t => W.at t=pack 8192 175 (entry R t)) u.val 48 48 (by omega) (by omega) words_01
  by_cases h2 : u.val<144
  · exact rangeNat_get (fun t => W.at t=pack 8192 175 (entry R t)) u.val 96 48 (by omega) (by omega) words_02
  by_cases h3 : u.val<192
  · exact rangeNat_get (fun t => W.at t=pack 8192 175 (entry R t)) u.val 144 48 (by omega) (by omega) words_03
  exact rangeNat_get (fun t => W.at t=pack 8192 175 (entry R t)) u.val 192 12 (by omega) (by omega) words_04
theorem all_rows (u : Fin 175) : projCheck (r:=12) row X Y Z W Q u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<48
  · exact rangeFin_get (fun t => projCheck (r:=12) row X Y Z W Q t=true) u 0 48 (by decide) (by omega) (by omega) rows_00
  by_cases h1 : u.val<96
  · exact rangeFin_get (fun t => projCheck (r:=12) row X Y Z W Q t=true) u 48 48 (by decide) (by omega) (by omega) rows_01
  by_cases h2 : u.val<144
  · exact rangeFin_get (fun t => projCheck (r:=12) row X Y Z W Q t=true) u 96 48 (by decide) (by omega) (by omega) rows_02
  exact rangeFin_get (fun t => projCheck (r:=12) row X Y Z W Q t=true) u 144 31 (by decide) (by omega) (by omega) rows_03
theorem complex_witness : Function.Surjective ((tangentMatrix (fun t : Fin 12 => fun i : Fin 5 => (fx X t i : ℂ)) (fun t : Fin 12 => fun j : Fin 5 => (fx Y t j : ℂ)) (fun t : Fin 12 => fun k : Fin 7 => (fx Z t k : ℂ))).submatrix row id).mulVec :=
  complex_surj_proj_sparse (by decide) row X Y Z R W Q all_words all_rows

#print axioms complex_witness
end RectangularH3.StarBlocks0338.GapTwoCore
