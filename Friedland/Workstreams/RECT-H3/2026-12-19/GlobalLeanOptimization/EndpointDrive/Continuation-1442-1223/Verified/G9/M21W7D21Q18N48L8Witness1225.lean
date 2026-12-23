import M21W7D21Q18N48L8Rows001225
import M21W7D21Q18N48L8Rows011225
import M21W7D21Q18N48L8Rows021225
import M21W7D21Q18N48L8Rows031225
import M21W7D21Q18N48L8Rows041225
import M21W7D21Q18N48L8Rows051225
import M21W7D21Q18N48L8Rows061225
import M21W7D21Q18N48L8Rows071225
import M21W7D21Q18N48L8Rows081225
import M21W7D21Q18N48L8Rows091225
import M21W7D21Q18N48L8Rows101225
import M21W7D21Q18N48L8Rows111225
import M21W7D21Q18N48L8Rows121225
import M21W7D21Q18N48L8Rows131225
namespace RectangularH3.M21W7D21Q18N48L81225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem all_rows (u : Fin 735) : checkRow u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<55
  · let j : Fin 55 := ⟨u.val-0,by omega⟩
    have hj : (⟨0+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows00 j
  by_cases h1 : u.val<110
  · let j : Fin 55 := ⟨u.val-55,by omega⟩
    have hj : (⟨55+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows01 j
  by_cases h2 : u.val<165
  · let j : Fin 55 := ⟨u.val-110,by omega⟩
    have hj : (⟨110+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows02 j
  by_cases h3 : u.val<220
  · let j : Fin 55 := ⟨u.val-165,by omega⟩
    have hj : (⟨165+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows03 j
  by_cases h4 : u.val<275
  · let j : Fin 55 := ⟨u.val-220,by omega⟩
    have hj : (⟨220+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows04 j
  by_cases h5 : u.val<330
  · let j : Fin 55 := ⟨u.val-275,by omega⟩
    have hj : (⟨275+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows05 j
  by_cases h6 : u.val<385
  · let j : Fin 55 := ⟨u.val-330,by omega⟩
    have hj : (⟨330+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows06 j
  by_cases h7 : u.val<440
  · let j : Fin 55 := ⟨u.val-385,by omega⟩
    have hj : (⟨385+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows07 j
  by_cases h8 : u.val<495
  · let j : Fin 55 := ⟨u.val-440,by omega⟩
    have hj : (⟨440+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows08 j
  by_cases h9 : u.val<550
  · let j : Fin 55 := ⟨u.val-495,by omega⟩
    have hj : (⟨495+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows09 j
  by_cases h10 : u.val<605
  · let j : Fin 55 := ⟨u.val-550,by omega⟩
    have hj : (⟨550+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows10 j
  by_cases h11 : u.val<660
  · let j : Fin 55 := ⟨u.val-605,by omega⟩
    have hj : (⟨605+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows11 j
  by_cases h12 : u.val<715
  · let j : Fin 55 := ⟨u.val-660,by omega⟩
    have hj : (⟨660+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows12 j
  let j : Fin 20 := ⟨u.val-715,by omega⟩
  have hj : (⟨715+j.val,by have := j.isLt; omega⟩ : Fin 735) = u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←hj]
  exact rows13 j
theorem masked_witness : ∃ x : Fin 108→Fin 5→ℂ, ∃ y : Fin 108→Fin 7→ℂ,
    ∃ z : Fin 108→Fin 21→ℂ, Function.Surjective
      (tangentMatrix x (liftMask (canonicalB 108 18) y) (liftMask (canonicalC 108 18 48 8) z)).mulVec := by
  apply binary_dual_mask_witness1140 (D:=D)
  · intro i j k
    have h := all_rows (rowId 5 7 21 (i,j,k))
    unfold checkRow at h
    simp only [Equiv.symm_apply_apply] at h
    exact eq_of_beq h
  · intro t ht j
    simp only [canonicalB,Finset.mem_filter,Finset.mem_univ,true_and] at ht
    revert t j
    decide +kernel
  · intro t ht k
    simp only [canonicalC,Finset.mem_filter,Finset.mem_univ,true_and] at ht
    revert t k
    decide +kernel
#print axioms masked_witness
end RectangularH3.M21W7D21Q18N48L81225
