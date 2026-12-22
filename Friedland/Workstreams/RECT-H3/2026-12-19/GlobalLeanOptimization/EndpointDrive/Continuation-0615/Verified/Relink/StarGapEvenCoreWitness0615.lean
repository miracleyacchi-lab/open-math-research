import StarGapEvenCoreRows000615
import StarGapEvenCoreRows010615
import StarGapEvenCoreRows020615
import StarGapEvenCoreRows030615
import StarGapEvenCoreRows040615
import StarGapEvenCoreRows050615
import StarGapEvenCoreRows060615
import StarGapEvenCoreRows070615
import StarGapEvenCoreRows080615
import StarGapEvenCoreRows090615
import StarGapEvenCoreRows100615
import StarGapEvenCoreRows110615
import StarGapEvenCoreRows120615
import StarGapEvenCoreRows130615
import StarGapEvenCoreRows140615
import StarGapEvenCoreRows150615
import StarGapEvenCoreRows160615
import StarGapEvenCoreRows170615
import StarGapEvenCoreRows180615
import StarRangeJoin0450
namespace RectangularH3.StarBlocks0338.GapEvenCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem all_rows (u : Fin 600) : projCheck (r:=24) row X Y Z W Q u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<32
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 0 32 (by decide) (by omega) (by omega) rows_00
  by_cases h1 : u.val<64
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 32 32 (by decide) (by omega) (by omega) rows_01
  by_cases h2 : u.val<96
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 64 32 (by decide) (by omega) (by omega) rows_02
  by_cases h3 : u.val<128
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 96 32 (by decide) (by omega) (by omega) rows_03
  by_cases h4 : u.val<160
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 128 32 (by decide) (by omega) (by omega) rows_04
  by_cases h5 : u.val<192
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 160 32 (by decide) (by omega) (by omega) rows_05
  by_cases h6 : u.val<224
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 192 32 (by decide) (by omega) (by omega) rows_06
  by_cases h7 : u.val<256
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 224 32 (by decide) (by omega) (by omega) rows_07
  by_cases h8 : u.val<288
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 256 32 (by decide) (by omega) (by omega) rows_08
  by_cases h9 : u.val<320
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 288 32 (by decide) (by omega) (by omega) rows_09
  by_cases h10 : u.val<352
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 320 32 (by decide) (by omega) (by omega) rows_10
  by_cases h11 : u.val<384
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 352 32 (by decide) (by omega) (by omega) rows_11
  by_cases h12 : u.val<416
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 384 32 (by decide) (by omega) (by omega) rows_12
  by_cases h13 : u.val<448
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 416 32 (by decide) (by omega) (by omega) rows_13
  by_cases h14 : u.val<480
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 448 32 (by decide) (by omega) (by omega) rows_14
  by_cases h15 : u.val<512
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 480 32 (by decide) (by omega) (by omega) rows_15
  by_cases h16 : u.val<544
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 512 32 (by decide) (by omega) (by omega) rows_16
  by_cases h17 : u.val<576
  · exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 544 32 (by decide) (by omega) (by omega) rows_17
  exact rangeFin_get (fun t => projCheck (r:=24) row X Y Z W Q t=true) u 576 24 (by decide) (by omega) (by omega) rows_18
theorem complex_witness : Function.Surjective ((tangentMatrix (fun t : Fin 24 => fun i : Fin 5 => (fx X t i : ℂ)) (fun t : Fin 24 => fun j : Fin 10 => (fx Y t j : ℂ)) (fun t : Fin 24 => fun k : Fin 12 => (fx Z t k : ℂ))).submatrix row id).mulVec :=
  complex_surj_proj_sparse (by decide) row X Y Z R W Q all_words all_rows

#print axioms complex_witness
end RectangularH3.StarBlocks0338.GapEvenCore
