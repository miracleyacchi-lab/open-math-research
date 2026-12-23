import M21W7D5Q18N12L2Rows001225
import M21W7D5Q18N12L2Rows011225
import M21W7D5Q18N12L2Rows021225
import M21W7D5Q18N12L2Rows031225
namespace RectangularH3.M21W7D5Q18N12L21225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem all_rows (u : Fin 175) : checkRow u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<55
  · let j : Fin 55 := ⟨u.val-0,by omega⟩
    have hj : (⟨0+j.val,by have := j.isLt; omega⟩ : Fin 175) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows00 j
  by_cases h1 : u.val<110
  · let j : Fin 55 := ⟨u.val-55,by omega⟩
    have hj : (⟨55+j.val,by have := j.isLt; omega⟩ : Fin 175) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows01 j
  by_cases h2 : u.val<165
  · let j : Fin 55 := ⟨u.val-110,by omega⟩
    have hj : (⟨110+j.val,by have := j.isLt; omega⟩ : Fin 175) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows02 j
  let j : Fin 10 := ⟨u.val-165,by omega⟩
  have hj : (⟨165+j.val,by have := j.isLt; omega⟩ : Fin 175) = u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←hj]
  exact rows03 j
theorem masked_witness : ∃ x : Fin 108→Fin 5→ℂ, ∃ y : Fin 108→Fin 7→ℂ,
    ∃ z : Fin 108→Fin 5→ℂ, Function.Surjective
      (tangentMatrix x (liftMask (canonicalB 108 18) y) (liftMask (canonicalC 108 18 12 2) z)).mulVec := by
  apply binary_dual_mask_witness1140 (D:=D)
  · intro i j k
    have h := all_rows (rowId 5 7 5 (i,j,k))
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
end RectangularH3.M21W7D5Q18N12L21225
