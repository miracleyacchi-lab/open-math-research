import FourCyclicCarry1338
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Fin
namespace RectangularH3.Four.V24
open scoped BigOperators

/-- The actual cyclic shift by v, in the same orientation as column i=π j. -/
def cyclicShiftPerm1338 {l v : ℕ} (hv:v<l) : Equiv.Perm (Fin l) :=
  letI : NeZero l := ⟨by omega⟩
  Equiv.addRight (⟨v,hv⟩:Fin l)

theorem cyclic_shift_val1338 {l v : ℕ} (hv:v<l) (j:Fin l) :
    (cyclicShiftPerm1338 hv j).val=(j.val+v)%l := by
  unfold cyclicShiftPerm1338
  rfl

theorem carryDegrees_sum1338 {l q v : ℕ} (hv:v≤l) :
    (∑ j:Fin l,carryDegrees1338 l q v j)=q*l+v := by
  classical
  have hleft : (Finset.univ.filter fun j:Fin l=>j.val<l-v).card=l-v := by
    rw [Fin.card_filter_val_lt,min_eq_right (by omega)]
  have ht := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin l))) (fun j=>j.val<l-v)
  rw [hleft,Finset.card_univ,Fintype.card_fin] at ht
  have hright : (Finset.univ.filter fun j:Fin l=>¬ j.val<l-v).card=v := by omega
  unfold carryDegrees1338
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,hleft,hright]
  rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel hv,Nat.mul_comm l q]

#print axioms cyclic_shift_val1338
#print axioms carryDegrees_sum1338
end RectangularH3.Four.V24
