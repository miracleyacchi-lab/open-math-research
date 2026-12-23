import M12W8D7Q21N15L5Rows001225
import M12W8D7Q21N15L5Rows011225
import M12W8D7Q21N15L5Rows021225
namespace RectangularH3.M12W8D7Q21N15L51225
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem all_rows (u : Fin 280) : checkRow u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<115
  · let j : Fin 115 := ⟨u.val-0,by omega⟩
    have hj : (⟨0+j.val,by have := j.isLt; omega⟩ : Fin 280) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows00 j
  by_cases h1 : u.val<230
  · let j : Fin 115 := ⟨u.val-115,by omega⟩
    have hj : (⟨115+j.val,by have := j.isLt; omega⟩ : Fin 280) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows01 j
  let j : Fin 50 := ⟨u.val-230,by omega⟩
  have hj : (⟨230+j.val,by have := j.isLt; omega⟩ : Fin 280) = u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←hj]
  exact rows02 j
theorem masked_witness : ∃ x : Fin 63→Fin 5→ℂ, ∃ y : Fin 63→Fin 8→ℂ,
    ∃ z : Fin 63→Fin 7→ℂ, Function.Surjective
      (tangentMatrix x (liftMask (canonicalB 63 21) y) (liftMask (canonicalC 63 21 15 5) z)).mulVec := by
  apply binary_dual_mask_witness1140 (D:=D)
  · intro i j k
    have h := all_rows (rowId 5 8 7 (i,j,k))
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
end RectangularH3.M12W8D7Q21N15L51225
