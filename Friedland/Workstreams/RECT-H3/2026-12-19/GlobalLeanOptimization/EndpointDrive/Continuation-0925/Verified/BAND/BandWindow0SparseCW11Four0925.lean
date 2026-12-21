import BandWindow0SparseCWCore0925
import Mathlib.Algebra.BigOperators.Fin
namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem win0_pair_free_arm1_tail_0925 (k : Fin 10) :
    win0PairFreeArm 1 (Fin.natAdd 3 k) = Fin.natAdd 24 k := by
  apply Fin.ext
  change 8+13*1+(3+k.val)=24+k.val
  omega

/-- Three dense slots and just one slot from slice K's unit tail. -/
theorem win0_actual_CW11_four_0925 (j : Fin 30) (k0 : Fin 10)
    (hsupp : ∀ k : Fin 10, win0WSmall (Fin.natAdd 24 k) j =
      if k=k0 then win0WSmall (Fin.natAdd 24 k) j else 0) :
    win0Physical win0K 11 j =
      (∑ k : Fin 3, win0YSmall (Fin.castAdd 10 k) *
        win0WSmall (win0PairFreeArm 1 (Fin.castAdd 10 k)) j) +
        win0YSmall (Fin.natAdd 3 k0) * win0WSmall (Fin.natAdd 24 k0) j := by
  change win0Physical win0K ⟨10+(1:Fin 2).val,by decide⟩ j = _
  rw [win0_actual_CW_tail_0925,Fin.sum_univ_add (a:=3) (b:=10)]
  simp only [win0_pair_free_arm1_tail_0925]
  have h (k : Fin 10) : win0YSmall (Fin.natAdd 3 k) *
        win0WSmall (Fin.natAdd 24 k) j =
      if k=k0 then win0YSmall (Fin.natAdd 3 k) *
        win0WSmall (Fin.natAdd 24 k) j else 0 := by
    by_cases e : k=k0
    · rw [if_pos e]
    · rw [if_neg e,hsupp k,if_neg e,mul_zero]
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ k0)]

#print axioms win0_actual_CW11_four_0925
end RectangularH3.LowDeficit.BAND
