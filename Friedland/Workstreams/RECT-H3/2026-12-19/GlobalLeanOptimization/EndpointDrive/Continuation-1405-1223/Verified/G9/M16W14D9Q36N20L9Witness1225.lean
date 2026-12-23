import M16W14D9Q36N20L9Rows001225
import M16W14D9Q36N20L9Rows011225
import M16W14D9Q36N20L9Rows021225
import M16W14D9Q36N20L9Rows031225
import M16W14D9Q36N20L9Rows041225
import M16W14D9Q36N20L9Rows051225
import M16W14D9Q36N20L9Rows061225
import M16W14D9Q36N20L9Rows071225
import M16W14D9Q36N20L9Rows081225
import M16W14D9Q36N20L9Rows091225
namespace RectangularH3.M16W14D9Q36N20L91225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem all_rows (u : Fin 630) : checkRow u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<65
  · let j : Fin 65 := ⟨u.val-0,by omega⟩
    have hj : (⟨0+j.val,by have := j.isLt; omega⟩ : Fin 630) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows00 j
  by_cases h1 : u.val<130
  · let j : Fin 65 := ⟨u.val-65,by omega⟩
    have hj : (⟨65+j.val,by have := j.isLt; omega⟩ : Fin 630) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows01 j
  by_cases h2 : u.val<195
  · let j : Fin 65 := ⟨u.val-130,by omega⟩
    have hj : (⟨130+j.val,by have := j.isLt; omega⟩ : Fin 630) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows02 j
  by_cases h3 : u.val<260
  · let j : Fin 65 := ⟨u.val-195,by omega⟩
    have hj : (⟨195+j.val,by have := j.isLt; omega⟩ : Fin 630) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows03 j
  by_cases h4 : u.val<325
  · let j : Fin 65 := ⟨u.val-260,by omega⟩
    have hj : (⟨260+j.val,by have := j.isLt; omega⟩ : Fin 630) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows04 j
  by_cases h5 : u.val<390
  · let j : Fin 65 := ⟨u.val-325,by omega⟩
    have hj : (⟨325+j.val,by have := j.isLt; omega⟩ : Fin 630) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows05 j
  by_cases h6 : u.val<455
  · let j : Fin 65 := ⟨u.val-390,by omega⟩
    have hj : (⟨390+j.val,by have := j.isLt; omega⟩ : Fin 630) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows06 j
  by_cases h7 : u.val<520
  · let j : Fin 65 := ⟨u.val-455,by omega⟩
    have hj : (⟨455+j.val,by have := j.isLt; omega⟩ : Fin 630) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows07 j
  by_cases h8 : u.val<585
  · let j : Fin 65 := ⟨u.val-520,by omega⟩
    have hj : (⟨520+j.val,by have := j.isLt; omega⟩ : Fin 630) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows08 j
  let j : Fin 45 := ⟨u.val-585,by omega⟩
  have hj : (⟨585+j.val,by have := j.isLt; omega⟩ : Fin 630) = u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←hj]
  exact rows09 j
theorem masked_witness : ∃ x : Fin 83→Fin 5→ℂ, ∃ y : Fin 83→Fin 14→ℂ,
    ∃ z : Fin 83→Fin 9→ℂ, Function.Surjective
      (tangentMatrix x (liftMask (canonicalB 83 36) y) (liftMask (canonicalC 83 36 20 9) z)).mulVec := by
  apply binary_dual_mask_witness1140 (D:=D)
  · intro i j k
    have h := all_rows (rowId 5 14 9 (i,j,k))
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
end RectangularH3.M16W14D9Q36N20L91225
