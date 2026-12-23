import M15W5D11Q13N24L4Rows001225
import M15W5D11Q13N24L4Rows011225
import M15W5D11Q13N24L4Rows021225
namespace RectangularH3.M15W5D11Q13N24L41225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem all_rows (u : Fin 275) : checkRow u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<115
  · let j : Fin 115 := ⟨u.val-0,by omega⟩
    have hj : (⟨0+j.val,by have := j.isLt; omega⟩ : Fin 275) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows00 j
  by_cases h1 : u.val<230
  · let j : Fin 115 := ⟨u.val-115,by omega⟩
    have hj : (⟨115+j.val,by have := j.isLt; omega⟩ : Fin 275) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows01 j
  let j : Fin 45 := ⟨u.val-230,by omega⟩
  have hj : (⟨230+j.val,by have := j.isLt; omega⟩ : Fin 275) = u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←hj]
  exact rows02 j
theorem masked_witness : ∃ x : Fin 78→Fin 5→ℂ, ∃ y : Fin 78→Fin 5→ℂ,
    ∃ z : Fin 78→Fin 11→ℂ, Function.Surjective
      (tangentMatrix x (liftMask (canonicalB 78 13) y) (liftMask (canonicalC 78 13 24 4) z)).mulVec := by
  apply binary_dual_mask_witness1140 (D:=D)
  · intro i j k
    have h := all_rows (rowId 5 5 11 (i,j,k))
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
end RectangularH3.M15W5D11Q13N24L41225
