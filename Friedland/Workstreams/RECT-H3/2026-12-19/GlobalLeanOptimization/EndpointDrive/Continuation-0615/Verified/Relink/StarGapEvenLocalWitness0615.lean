import StarGapEvenLocalRows000615
import StarGapEvenLocalRows010615
import StarGapEvenLocalRows020615
import StarGapEvenLocalRows030615
import StarGapEvenLocalRows040615
import StarGapEvenLocalRows050615
import StarGapEvenLocalRows060615
import StarGapEvenLocalRows070615
import StarRangeJoin0450
import StarGapEvenLocalBound0615
namespace RectangularH3.StarBlocks0338.GapEvenLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem all_rows (u : Fin 240) : projCheck (r:=29) row X Y Z W Q u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<32
  · exact rangeFin_get (fun t => projCheck (r:=29) row X Y Z W Q t=true) u 0 32 (by decide) (by omega) (by omega) rows_00
  by_cases h1 : u.val<64
  · exact rangeFin_get (fun t => projCheck (r:=29) row X Y Z W Q t=true) u 32 32 (by decide) (by omega) (by omega) rows_01
  by_cases h2 : u.val<96
  · exact rangeFin_get (fun t => projCheck (r:=29) row X Y Z W Q t=true) u 64 32 (by decide) (by omega) (by omega) rows_02
  by_cases h3 : u.val<128
  · exact rangeFin_get (fun t => projCheck (r:=29) row X Y Z W Q t=true) u 96 32 (by decide) (by omega) (by omega) rows_03
  by_cases h4 : u.val<160
  · exact rangeFin_get (fun t => projCheck (r:=29) row X Y Z W Q t=true) u 128 32 (by decide) (by omega) (by omega) rows_04
  by_cases h5 : u.val<192
  · exact rangeFin_get (fun t => projCheck (r:=29) row X Y Z W Q t=true) u 160 32 (by decide) (by omega) (by omega) rows_05
  by_cases h6 : u.val<224
  · exact rangeFin_get (fun t => projCheck (r:=29) row X Y Z W Q t=true) u 192 32 (by decide) (by omega) (by omega) rows_06
  exact rangeFin_get (fun t => projCheck (r:=29) row X Y Z W Q t=true) u 224 16 (by decide) (by omega) (by omega) rows_07
theorem complex_witness : Function.Surjective ((tangentMatrix (fun t : Fin 29 => fun i : Fin 5 => (fx X t i : ℂ)) (fun t : Fin 29 => fun j : Fin 12 => (fx Y t j : ℂ)) (fun t : Fin 29 => fun k : Fin 14 => (fx Z t k : ℂ))).submatrix row id).mulVec :=
  complex_surj_proj_sparse_bound0615 row X Y Z R W Q gap_even_local_digit_bound all_words all_rows

#print axioms complex_witness
end RectangularH3.StarBlocks0338.GapEvenLocal
