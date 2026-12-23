import M18D1DualMaskedRows001140
import FiveM18DualPlan1140
import DualMaskedPeriodBinary1140
import M18D4DualMaskedRows001140
import M18D4DualMaskedRows011140
import M18D4DualMaskedRows021140
import M18D4DualMaskedRows031140

namespace RectangularH3.M18D1DualMasked1140
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
open FiveM18Plan1140
theorem all_rows (u : Fin 60) : checkRow u=true := by
  have hu:=u.isLt
  let j : Fin 60 := ⟨u.val-0,by omega⟩
  have hj : (⟨0+j.val,by have := j.isLt; omega⟩ : Fin 60) = u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←hj]
  exact rows00 j
theorem masked_witness : ∃ x : Fin 93→Fin 5→ℂ, ∃ y : Fin 93→Fin 12→ℂ,
    ∃ z : Fin 93→Fin 1→ℂ, Function.Surjective
      (tangentMatrix x (liftMask Bs y) (liftMask (Cs 1) z)).mulVec := by
  apply binary_dual_mask_witness1140 (D:=D)
  · intro i j k
    have h := all_rows (rowId 5 12 1 (i,j,k))
    unfold checkRow at h
    simp only [Equiv.symm_apply_apply] at h
    exact eq_of_beq h
  · intro t ht j
    simp only [Bs,Finset.mem_filter,Finset.mem_univ,true_and] at ht
    revert t j
    decide +kernel
  · intro t ht k
    simp only [Cs,Finset.mem_filter,Finset.mem_univ,true_and] at ht
    revert t k
    decide +kernel
#print axioms masked_witness
end RectangularH3.M18D1DualMasked1140

namespace RectangularH3.M18D4DualMasked1140
open FastBinary
open Binary (factor accum index)
open SparseTangentPacked2033
open MaskedPeriod1140
set_option maxRecDepth 4000
set_option maxHeartbeats 0
open FiveM18Plan1140
theorem all_rows (u : Fin 240) : checkRow u=true := by
  have hu:=u.isLt
  by_cases h0 : u.val<60
  · let j : Fin 60 := ⟨u.val-0,by omega⟩
    have hj : (⟨0+j.val,by have := j.isLt; omega⟩ : Fin 240) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows00 j
  by_cases h1 : u.val<120
  · let j : Fin 60 := ⟨u.val-60,by omega⟩
    have hj : (⟨60+j.val,by have := j.isLt; omega⟩ : Fin 240) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows01 j
  by_cases h2 : u.val<180
  · let j : Fin 60 := ⟨u.val-120,by omega⟩
    have hj : (⟨120+j.val,by have := j.isLt; omega⟩ : Fin 240) = u := by
      apply Fin.ext
      dsimp [j]
      omega
    rw [←hj]
    exact rows02 j
  let j : Fin 60 := ⟨u.val-180,by omega⟩
  have hj : (⟨180+j.val,by have := j.isLt; omega⟩ : Fin 240) = u := by
    apply Fin.ext
    dsimp [j]
    omega
  rw [←hj]
  exact rows03 j
theorem masked_witness : ∃ x : Fin 93→Fin 5→ℂ, ∃ y : Fin 93→Fin 12→ℂ,
    ∃ z : Fin 93→Fin 4→ℂ, Function.Surjective
      (tangentMatrix x (liftMask Bs y) (liftMask (Cs 3) z)).mulVec := by
  apply binary_dual_mask_witness1140 (D:=D)
  · intro i j k
    have h := all_rows (rowId 5 12 4 (i,j,k))
    unfold checkRow at h
    simp only [Equiv.symm_apply_apply] at h
    exact eq_of_beq h
  · intro t ht j
    simp only [Bs,Finset.mem_filter,Finset.mem_univ,true_and] at ht
    revert t j
    decide +kernel
  · intro t ht k
    simp only [Cs,Finset.mem_filter,Finset.mem_univ,true_and] at ht
    revert t k
    decide +kernel
#print axioms masked_witness
end RectangularH3.M18D4DualMasked1140

namespace RectangularH3.FiveM18Plan1140

theorem grid_5_36_41_1140 : GridSpan 5 36 41 93 :=
  grid_of_two_masks1140 M18D4DualMasked1140.masked_witness M18D1DualMasked1140.masked_witness

#print axioms grid_5_36_41_1140
end RectangularH3.FiveM18Plan1140
