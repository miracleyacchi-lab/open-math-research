import StarOddLocalWords000338
import StarOddLocalWords010338
import StarOddLocalWords020338
import StarOddLocalWords030338
import StarOddLocalRows000338
import StarOddLocalRows010338
namespace RectangularH3.StarBlocks0338.OddLocal
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem all_words (u : Fin 176) : W.at u=pack 8192 90 (entry R u) := by
  have hu:=u.isLt
  by_cases hl0 : u.val<48
  · let j : Fin 48 := ⟨u.val-0,by omega⟩
    have he : 0+j.val=u.val := by dsimp [j];omega
    simpa only [he] using words_00 j
  by_cases hl1 : u.val<96
  · let j : Fin 48 := ⟨u.val-48,by omega⟩
    have he : 48+j.val=u.val := by dsimp [j];omega
    simpa only [he] using words_01 j
  by_cases hl2 : u.val<144
  · let j : Fin 48 := ⟨u.val-96,by omega⟩
    have he : 96+j.val=u.val := by dsimp [j];omega
    simpa only [he] using words_02 j
  let j : Fin 32 := ⟨u.val-144,by omega⟩
  have he : 144+j.val=u.val := by dsimp [j];omega
  simpa only [he] using words_03 j
theorem all_rows (u : Fin 90) : projCheck (r:=11) row X Y Z W Q u=true := by
  have hu:=u.isLt
  by_cases hl0 : u.val<48
  · let j : Fin 48 := ⟨u.val-0,by omega⟩
    have he : (⟨0+j.val,by have := j.isLt;omega⟩ : Fin 90)=u := by apply Fin.ext;dsimp [j];omega
    simpa only [he] using rows_00 j
  let j : Fin 42 := ⟨u.val-48,by omega⟩
  have he : (⟨48+j.val,by have := j.isLt;omega⟩ : Fin 90)=u := by apply Fin.ext;dsimp [j];omega
  simpa only [he] using rows_01 j
theorem complex_witness : Function.Surjective ((tangentMatrix (fun t : Fin 11 => fun i : Fin 5 => (fx X t i : ℂ)) (fun t : Fin 11 => fun j : Fin 5 => (fx Y t j : ℂ)) (fun t : Fin 11 => fun k : Fin 6 => (fx Z t k : ℂ))).submatrix row id).mulVec :=
  complex_surj_proj_sparse (by decide) row X Y Z R W Q all_words all_rows
#print axioms complex_witness
end RectangularH3.StarBlocks0338.OddLocal
