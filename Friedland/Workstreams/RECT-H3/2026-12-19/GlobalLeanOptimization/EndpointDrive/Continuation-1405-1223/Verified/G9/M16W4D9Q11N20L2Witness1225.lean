import M16W4D9Q11N20L2Rows001225
import M16W4D9Q11N20L2Rows011225
import M16W4D9Q11N20L2Rows021225
namespace RectangularH3.M16W4D9Q11N20L21225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem all_rows (u : Fin 180) : checkRow u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<65
  · let j : Fin 65 := ⟨u.val-0,by omega⟩
    have hj : (⟨0+j.val,by have := j.isLt; omega⟩ : Fin 180) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows00 j
  by_cases h1 : u.val<130
  · let j : Fin 65 := ⟨u.val-65,by omega⟩
    have hj : (⟨65+j.val,by have := j.isLt; omega⟩ : Fin 180) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows01 j
  let j : Fin 50 := ⟨u.val-130,by omega⟩
  have hj : (⟨130+j.val,by have := j.isLt; omega⟩ : Fin 180) = u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←hj]
  exact rows02 j
theorem masked_witness : ∃ x : Fin 83→Fin 5→ℂ, ∃ y : Fin 83→Fin 4→ℂ,
    ∃ z : Fin 83→Fin 9→ℂ, Function.Surjective
      (tangentMatrix x (liftMask (canonicalB 83 11) y) (liftMask (canonicalC 83 11 20 2) z)).mulVec := by
  apply binary_dual_mask_witness1140 (D:=D)
  · intro i j k
    have h := all_rows (rowId 5 4 9 (i,j,k))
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
end RectangularH3.M16W4D9Q11N20L21225
