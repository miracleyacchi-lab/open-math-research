import ThirdNumericAllocationPilotNext
import Mathlib.Logic.Equiv.Fin.Rotate

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

theorem allocOwnerPrefixSum_next (a r k : ℕ) : (∑ i : Fin k, allocOwnerNext a r i) = k*r/a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin k, allocOwnerNext a r i) + allocOwnerNext a r k = (k+1)*r/a
    rw [ih]
    have hm : k*r/a ≤ (k+1)*r/a :=
      Nat.div_le_div_right (Nat.mul_le_mul_right r (Nat.le_succ k))
    unfold allocOwnerNext
    omega

theorem allocRotateValue_next {a : ℕ} (ha : 3≤a) (i : Fin a) :
    (finRotate a i).val = (i.val+1)%a := by
  obtain ⟨k, rfl⟩ : ∃ k, a=k+2 := ⟨a-2, by omega⟩
  rw [finRotate_apply,Fin.val_add,Fin.val_one]

theorem allocRotatePrevValue_next {a : ℕ} (ha : 3≤a) (i : Fin a) :
    ((finRotate a).symm i).val = allocPriorNext a i := by
  obtain ⟨k, rfl⟩ : ∃ k, a=k+2 := ⟨a-2, by omega⟩
  rw [finRotate_symm_apply, Fin.val_sub, Fin.val_one]
  unfold allocPriorNext
  have he : (k+2-1)+i.val=i.val+(k+2)-1 := by omega
  rw [he]

#print axioms allocOwnerPrefixSum_next
#print axioms allocRotateValue_next
#print axioms allocRotatePrevValue_next
end RectangularH3.EarlyTransport46
