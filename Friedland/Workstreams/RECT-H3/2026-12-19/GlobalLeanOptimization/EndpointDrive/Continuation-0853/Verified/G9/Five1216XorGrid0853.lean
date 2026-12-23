import Five1216XorShard000853
import Five1216XorShard010853
import Five1216XorShard020853
import Five1216XorShard030853
import Five1216XorShard040853
import Five1216XorShard050853
import Five1216XorShard060853
import Five1216XorShard070853
import Five1216XorShard080853
import Five1216XorShard090853
namespace RectangularH3.Five1216Physical0853
open Packed5 SparseTangentXor0258
set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem all_rows (u : Fin 960) : checkRow 5 12 16 31 X Y Z B u = true := by
  have hu := u.isLt
  by_cases h0 : u.val < 100
  · let j : Fin 100 := ⟨u.val-0,by omega⟩
    have eq : (⟨0+j.val,by have := j.isLt;omega⟩ : Fin 960)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_00 j
  by_cases h1 : u.val < 200
  · let j : Fin 100 := ⟨u.val-100,by omega⟩
    have eq : (⟨100+j.val,by have := j.isLt;omega⟩ : Fin 960)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_01 j
  by_cases h2 : u.val < 300
  · let j : Fin 100 := ⟨u.val-200,by omega⟩
    have eq : (⟨200+j.val,by have := j.isLt;omega⟩ : Fin 960)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_02 j
  by_cases h3 : u.val < 400
  · let j : Fin 100 := ⟨u.val-300,by omega⟩
    have eq : (⟨300+j.val,by have := j.isLt;omega⟩ : Fin 960)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_03 j
  by_cases h4 : u.val < 500
  · let j : Fin 100 := ⟨u.val-400,by omega⟩
    have eq : (⟨400+j.val,by have := j.isLt;omega⟩ : Fin 960)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_04 j
  by_cases h5 : u.val < 600
  · let j : Fin 100 := ⟨u.val-500,by omega⟩
    have eq : (⟨500+j.val,by have := j.isLt;omega⟩ : Fin 960)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_05 j
  by_cases h6 : u.val < 700
  · let j : Fin 100 := ⟨u.val-600,by omega⟩
    have eq : (⟨600+j.val,by have := j.isLt;omega⟩ : Fin 960)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_06 j
  by_cases h7 : u.val < 800
  · let j : Fin 100 := ⟨u.val-700,by omega⟩
    have eq : (⟨700+j.val,by have := j.isLt;omega⟩ : Fin 960)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_07 j
  by_cases h8 : u.val < 900
  · let j : Fin 100 := ⟨u.val-800,by omega⟩
    have eq : (⟨800+j.val,by have := j.isLt;omega⟩ : Fin 960)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_08 j
  let j : Fin 60 := ⟨u.val-900,by omega⟩
  have eq : (⟨900+j.val,by have := j.isLt;omega⟩ : Fin 960)=u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←eq]
  exact rows_09 j
theorem grid_5_12_16_0853 : GridSpan 5 12 16 31 :=
  grid_of_xor (by decide) X Y Z B all_rows
#print axioms grid_5_12_16_0853
end RectangularH3.Five1216Physical0853
