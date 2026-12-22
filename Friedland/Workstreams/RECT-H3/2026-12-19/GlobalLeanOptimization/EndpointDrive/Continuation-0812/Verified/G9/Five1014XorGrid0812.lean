import Five1014XorShard000812
import Five1014XorShard010812
import Five1014XorShard020812
import Five1014XorShard030812
import Five1014XorShard040812
import Five1014XorShard050812
import Five1014XorShard060812
namespace RectangularH3.Five1014Physical0812
open Packed5 SparseTangentXor0258
set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem all_rows (u : Fin 700) : checkRow 5 10 14 26 X Y Z B u = true := by
  have hu := u.isLt
  by_cases h0 : u.val < 100
  · let j : Fin 100 := ⟨u.val-0,by omega⟩
    have eq : (⟨0+j.val,by have := j.isLt;omega⟩ : Fin 700)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_00 j
  by_cases h1 : u.val < 200
  · let j : Fin 100 := ⟨u.val-100,by omega⟩
    have eq : (⟨100+j.val,by have := j.isLt;omega⟩ : Fin 700)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_01 j
  by_cases h2 : u.val < 300
  · let j : Fin 100 := ⟨u.val-200,by omega⟩
    have eq : (⟨200+j.val,by have := j.isLt;omega⟩ : Fin 700)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_02 j
  by_cases h3 : u.val < 400
  · let j : Fin 100 := ⟨u.val-300,by omega⟩
    have eq : (⟨300+j.val,by have := j.isLt;omega⟩ : Fin 700)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_03 j
  by_cases h4 : u.val < 500
  · let j : Fin 100 := ⟨u.val-400,by omega⟩
    have eq : (⟨400+j.val,by have := j.isLt;omega⟩ : Fin 700)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_04 j
  by_cases h5 : u.val < 600
  · let j : Fin 100 := ⟨u.val-500,by omega⟩
    have eq : (⟨500+j.val,by have := j.isLt;omega⟩ : Fin 700)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_05 j
  let j : Fin 100 := ⟨u.val-600,by omega⟩
  have eq : (⟨600+j.val,by have := j.isLt;omega⟩ : Fin 700)=u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←eq]
  exact rows_06 j
theorem grid_5_10_14_0812 : GridSpan 5 10 14 26 :=
  grid_of_xor (by decide) X Y Z B all_rows
#print axioms grid_5_10_14_0812
end RectangularH3.Five1014Physical0812
