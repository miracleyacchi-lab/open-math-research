import A4ManyMark
import Mathlib.Algebra.Group.Fin.Basic

/-! A complete cycle in each donor column. Losing any one donor bucket
costs one row of each colour per complete turn, and at most one additional
row of any colour. Two extra buckets suffice whenever m ≤ 2n. -/
namespace RectangularH3.OneSided.Many
noncomputable section
open Fin.NatCast
variable {m n : ℕ} [NeZero m]

def rot (i : Fin n) : Fin m ≃ Fin m := Equiv.addLeft (i.val : Fin m)

def carry (h : m ≤ 2*n) (j : Fin m) (i : Fin n) : Fin (2*n) :=
  ⟨m*(i.val/m)+(rot i j).val, by
    have ht := (rot i j).isLt
    have hi := i.isLt
    by_cases q : n<m
    · rw [Nat.div_eq_of_lt (hi.trans q),mul_zero]
      omega
    · have hle := Nat.mul_div_le i.val m
      omega⟩

theorem res_carry (h : m ≤ 2*n) (j : Fin m) (i : Fin n) :
    ((carry h j i).val : Fin m) = rot i j := by
  apply Fin.ext
  rw [Fin.val_natCast]
  simp only [carry,Nat.mul_add_mod,Nat.mod_eq_of_lt (rot i j).isLt]

theorem carry_injective (h : m ≤ 2*n) (j : Fin m) : Function.Injective (carry h j) := by
  intro i l he
  have hrot : rot i j = rot l j := by rw [← res_carry h,← res_carry h,he]
  have hrem : i.val % m = l.val % m := by
    have hx : (i.val : Fin m) = (l.val : Fin m) := add_right_cancel
      (show (i.val : Fin m)+j = (l.val : Fin m)+j from hrot)
    exact congrArg Fin.val hx
  have hx := congrArg Fin.val he
  change m*(i.val/m)+(rot i j).val = m*(l.val/m)+(rot l j).val at hx
  rw [hrot] at hx
  apply Fin.ext
  have hi := Nat.mod_add_div i.val m
  have hl := Nat.mod_add_div l.val m
  omega

#print axioms carry_injective
end
end RectangularH3.OneSided.Many
