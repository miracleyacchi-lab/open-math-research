import Seven7717XorShard000711
import Seven7717XorShard010711
import Seven7717XorShard020711
import Seven7717XorShard030711
import Seven7717XorShard040711
import Seven7717XorShard050711
import Seven7717XorShard060711
namespace RectangularH3.Seven7717Physical0711
open Packed5 SparseTangentXor0258
set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem all_rows (u : Fin 833) : checkRow 7 7 17 29 X Y Z B u = true := by
  have hu := u.isLt
  by_cases h0 : u.val < 119
  · let j : Fin 119 := ⟨u.val-0,by omega⟩
    have eq : (⟨0+j.val,by have := j.isLt;omega⟩ : Fin 833)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_00 j
  by_cases h1 : u.val < 238
  · let j : Fin 119 := ⟨u.val-119,by omega⟩
    have eq : (⟨119+j.val,by have := j.isLt;omega⟩ : Fin 833)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_01 j
  by_cases h2 : u.val < 357
  · let j : Fin 119 := ⟨u.val-238,by omega⟩
    have eq : (⟨238+j.val,by have := j.isLt;omega⟩ : Fin 833)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_02 j
  by_cases h3 : u.val < 476
  · let j : Fin 119 := ⟨u.val-357,by omega⟩
    have eq : (⟨357+j.val,by have := j.isLt;omega⟩ : Fin 833)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_03 j
  by_cases h4 : u.val < 595
  · let j : Fin 119 := ⟨u.val-476,by omega⟩
    have eq : (⟨476+j.val,by have := j.isLt;omega⟩ : Fin 833)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_04 j
  by_cases h5 : u.val < 714
  · let j : Fin 119 := ⟨u.val-595,by omega⟩
    have eq : (⟨595+j.val,by have := j.isLt;omega⟩ : Fin 833)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_05 j
  let j : Fin 119 := ⟨u.val-714,by omega⟩
  have eq : (⟨714+j.val,by have := j.isLt;omega⟩ : Fin 833)=u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←eq]
  exact rows_06 j
theorem grid_7717_0711 : GridSpan 7 7 17 29 :=
  grid_of_xor (by decide) X Y Z B all_rows
#print axioms grid_7717_0711
end RectangularH3.Seven7717Physical0711
