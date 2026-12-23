import Five510XorShard001059
import Five510XorShard011059
import Five510XorShard021059
namespace RectangularH3.Five510Physical1059
open Packed5 SparseTangentXor0258
set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem all_rows (u : Fin 250) : checkRow 5 5 10 14 X Y Z B u = true := by
  have hu := u.isLt
  by_cases h0 : u.val < 100
  · let j : Fin 100 := ⟨u.val-0,by omega⟩
    have eq : (⟨0+j.val,by have := j.isLt;omega⟩ : Fin 250)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_00 j
  by_cases h1 : u.val < 200
  · let j : Fin 100 := ⟨u.val-100,by omega⟩
    have eq : (⟨100+j.val,by have := j.isLt;omega⟩ : Fin 250)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_01 j
  let j : Fin 50 := ⟨u.val-200,by omega⟩
  have eq : (⟨200+j.val,by have := j.isLt;omega⟩ : Fin 250)=u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←eq]
  exact rows_02 j
theorem grid_5_5_10_1059 : GridSpan 5 5 10 14 :=
  grid_of_xor (by decide) X Y Z B all_rows
#print axioms grid_5_5_10_1059
end RectangularH3.Five510Physical1059
