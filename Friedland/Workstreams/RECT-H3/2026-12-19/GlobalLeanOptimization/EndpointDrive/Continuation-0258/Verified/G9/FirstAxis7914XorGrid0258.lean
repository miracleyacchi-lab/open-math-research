import FirstAxis7914XorShard000258
import FirstAxis7914XorShard010258
import FirstAxis7914XorShard020258
import FirstAxis7914XorShard030258
import FirstAxis7914XorShard040258
import FirstAxis7914XorShard050258
import FirstAxis7914XorShard060258
import FirstAxis7914XorShard070258
import FirstAxis7914XorShard080258
namespace RectangularH3.Noncyclic79140258
open Packed5 SparseTangentXor0258
set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem all_rows (u : Fin 882) : checkRow 7 9 14 32 X Y Z B u = true := by
  have hu := u.isLt
  by_cases h0 : u.val < 98
  · let j : Fin 98 := ⟨u.val-0,by omega⟩
    have eq : (⟨0+j.val,by have := j.isLt;omega⟩ : Fin 882)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_00 j
  by_cases h1 : u.val < 196
  · let j : Fin 98 := ⟨u.val-98,by omega⟩
    have eq : (⟨98+j.val,by have := j.isLt;omega⟩ : Fin 882)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_01 j
  by_cases h2 : u.val < 294
  · let j : Fin 98 := ⟨u.val-196,by omega⟩
    have eq : (⟨196+j.val,by have := j.isLt;omega⟩ : Fin 882)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_02 j
  by_cases h3 : u.val < 392
  · let j : Fin 98 := ⟨u.val-294,by omega⟩
    have eq : (⟨294+j.val,by have := j.isLt;omega⟩ : Fin 882)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_03 j
  by_cases h4 : u.val < 490
  · let j : Fin 98 := ⟨u.val-392,by omega⟩
    have eq : (⟨392+j.val,by have := j.isLt;omega⟩ : Fin 882)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_04 j
  by_cases h5 : u.val < 588
  · let j : Fin 98 := ⟨u.val-490,by omega⟩
    have eq : (⟨490+j.val,by have := j.isLt;omega⟩ : Fin 882)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_05 j
  by_cases h6 : u.val < 686
  · let j : Fin 98 := ⟨u.val-588,by omega⟩
    have eq : (⟨588+j.val,by have := j.isLt;omega⟩ : Fin 882)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_06 j
  by_cases h7 : u.val < 784
  · let j : Fin 98 := ⟨u.val-686,by omega⟩
    have eq : (⟨686+j.val,by have := j.isLt;omega⟩ : Fin 882)=u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←eq]
    exact rows_07 j
  let j : Fin 98 := ⟨u.val-784,by omega⟩
  have eq : (⟨784+j.val,by have := j.isLt;omega⟩ : Fin 882)=u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←eq]
  exact rows_08 j
theorem grid_7914 : GridSpan 7 9 14 32 :=
  grid_of_xor (by decide) X Y Z B all_rows
#print axioms grid_7914
end RectangularH3.Noncyclic79140258
