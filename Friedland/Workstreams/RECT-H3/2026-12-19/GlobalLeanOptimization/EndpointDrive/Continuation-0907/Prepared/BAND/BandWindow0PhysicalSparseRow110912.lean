import BandWindow0PhysicalSparseTail0912R2
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

/-- The slice nullspace records all use the literal free coordinates
24,..,33. Only these identity-tail entries are compared here. -/
theorem win0_K_unit_tail_0912 (g : Fin 3) (l k : Fin 10) :
    win0K g (Fin.natAdd 24 l) k = if l = k then 1 else 0 := by
  fin_cases g <;> fin_cases l <;> fin_cases k <;> decide +kernel

private theorem win0_pair_free_arm1_tail (k : Fin 10) :
    win0PairFreeArm 1 (Fin.natAdd 3 k) = Fin.natAdd 24 k := by
  apply Fin.ext
  change 8+13*1+(3+k.val)=24+k.val
  omega

private def win0Row11Slot (j : Fin 30) : Fin 10 :=
  ⟨j.val % 10, Nat.mod_lt _ (by decide)⟩

/-- In row 11 only three columns of C meet the dense part of W.
The fourth term is its unique free-coordinate match. -/
theorem win0_CW_row11_four_terms_0912 (j : Fin 30) :
    (win0CArchived * win0WSmall) 11 j =
      (∑ k : Fin 3, win0YSmall (Fin.castAdd 10 k) *
        win0WSmall (win0PairFreeArm 1 (Fin.castAdd 10 k)) j) +
        win0YSmall (Fin.natAdd 3 (win0Row11Slot j)) *
          win0WSmall (Fin.natAdd 24 (win0Row11Slot j)) j := by
  change (win0CArchived * win0WSmall) ⟨10+(1:Fin 2).val,_⟩ j = _
  rw [win0_CW_tail_arm_sparse,Fin.sum_univ_add (a:=3) (b:=10)]
  simp only [win0_pair_free_arm1_tail]
  have h (k : Fin 10) :
      win0YSmall (Fin.natAdd 3 k) * win0WSmall (Fin.natAdd 24 k) j =
        if k = win0Row11Slot j then
          win0YSmall (Fin.natAdd 3 k) * win0WSmall (Fin.natAdd 24 k) j else 0 := by
    by_cases hh : k = win0Row11Slot j
    · rw [if_pos hh]
    · rw [if_neg hh]
      have hz : win0WSmall (Fin.natAdd 24 k) j = 0 := by
        unfold win0WSmall
        change _ * win0K _ (Fin.natAdd 24 k) (win0Row11Slot j) = 0
        rw [win0_K_unit_tail_0912, if_neg hh, mul_zero]
      rw [hz,mul_zero]
  simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem win0_CW_row11_verified_0912 (j : Fin 30) :
    (win0CArchived * win0WSmall) 11 j = win0A 11 j := by
  rw [win0_CW_row11_four_terms_0912]
  fin_cases j <;> decide +kernel

theorem win0_physical_row11_verified_0912 (j : Fin 30) :
    win0Physical win0K 11 j = win0A 11 j := by
  rw [win0_physical_factor, Matrix.mul_apply]
  calc
    _ = ∑ k : Fin 34, win0CArchived 11 k * win0WSmall k j := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show (11:Fin 24) = ⟨10+(1:Fin 2).val,_⟩ from rfl,
        win0_C_read_tail_arm 1]
    _ = _ := win0_CW_row11_verified_0912 j

#print axioms win0_K_unit_tail_0912
#print axioms win0_CW_row11_four_terms_0912
#print axioms win0_physical_row11_verified_0912
end RectangularH3.LowDeficit.BAND
