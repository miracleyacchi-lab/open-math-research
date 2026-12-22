import StarOddCoreWords000338
import StarOddCoreWords010338
import StarOddCoreRows000338
import StarOddCoreRows010338
namespace RectangularH3.StarBlocks0338.OddCore
open Packed5 SparseTangentPacked2033
set_option maxRecDepth 4000
set_option maxHeartbeats 0
theorem all_words (u : Fin 72) : W.at u=pack 8192 60 (entry R u) := by
  have hu:=u.isLt
  by_cases hl0 : u.val<48
  · let j : Fin 48 := ⟨u.val-0,by omega⟩
    have he : 0+j.val=u.val := by dsimp [j];omega
    simpa only [he] using words_00 j
  let j : Fin 24 := ⟨u.val-48,by omega⟩
  have he : 48+j.val=u.val := by dsimp [j];omega
  simpa only [he] using words_01 j
theorem all_rows (u : Fin 60) : projCheck (r:=6) row X Y Z W Q u=true := by
  have hu:=u.isLt
  by_cases hl0 : u.val<48
  · let j : Fin 48 := ⟨u.val-0,by omega⟩
    have he : (⟨0+j.val,by have := j.isLt;omega⟩ : Fin 60)=u := by apply Fin.ext;dsimp [j];omega
    simpa only [he] using rows_00 j
  let j : Fin 12 := ⟨u.val-48,by omega⟩
  have he : (⟨48+j.val,by have := j.isLt;omega⟩ : Fin 60)=u := by apply Fin.ext;dsimp [j];omega
  simpa only [he] using rows_01 j
theorem complex_witness : Function.Surjective ((tangentMatrix (fun t : Fin 6 => fun i : Fin 5 => (fx X t i : ℂ)) (fun t : Fin 6 => fun j : Fin 3 => (fx Y t j : ℂ)) (fun t : Fin 6 => fun k : Fin 4 => (fx Z t k : ℂ))).submatrix row id).mulVec :=
  complex_surj_proj_sparse (by decide) row X Y Z R W Q all_words all_rows
#print axioms complex_witness
end RectangularH3.StarBlocks0338.OddCore
