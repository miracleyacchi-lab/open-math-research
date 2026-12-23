import Five812XorShard000853
import Five812XorShard010853
import Five812XorShard020853
import Five812XorShard030853
import Five812XorShard040853
namespace RectangularH3.Five812Physical0853
open Packed5 SparseTangentXor0258
set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem all_rows (u : Fin 480) : checkRow 5 8 12 21 X Y Z B u = true := by
  have hu := u.isLt
  by_cases h0 : u.val < 100
  · let j : Fin 100 := ⟨u.val-0,by omega⟩
    have eq : (⟨0+j.val,by have := j.isLt;omega⟩ : Fin 480)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_00 j
  by_cases h1 : u.val < 200
  · let j : Fin 100 := ⟨u.val-100,by omega⟩
    have eq : (⟨100+j.val,by have := j.isLt;omega⟩ : Fin 480)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_01 j
  by_cases h2 : u.val < 300
  · let j : Fin 100 := ⟨u.val-200,by omega⟩
    have eq : (⟨200+j.val,by have := j.isLt;omega⟩ : Fin 480)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_02 j
  by_cases h3 : u.val < 400
  · let j : Fin 100 := ⟨u.val-300,by omega⟩
    have eq : (⟨300+j.val,by have := j.isLt;omega⟩ : Fin 480)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_03 j
  let j : Fin 80 := ⟨u.val-400,by omega⟩
  have eq : (⟨400+j.val,by have := j.isLt;omega⟩ : Fin 480)=u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←eq]
  exact rows_04 j
theorem grid_5_8_12_0853 : GridSpan 5 8 12 21 :=
  grid_of_xor (by decide) X Y Z B all_rows
#print axioms grid_5_8_12_0853
end RectangularH3.Five812Physical0853
