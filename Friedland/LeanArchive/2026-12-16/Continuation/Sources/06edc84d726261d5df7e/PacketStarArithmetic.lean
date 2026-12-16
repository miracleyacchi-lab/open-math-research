import Mathlib.Algebra.Order.Floor.Div

/-! # The cyclic-star budget directly from the official ceiling -/
namespace RectangularH3.Packet.Star
open scoped Nat

variable {a b c m k e n r : ℕ}

theorem exact_budget (ha : 3≤a) (hr : r=a*m) (hb : b=m+k)
    (hceil : r=a*b*c ⌈/⌉ (a+b+c-2)) : k*c≤m*(a+b-2) := by
  have h₀ : a*b*c ≤ (a+b+c-2)*r := by
    rw [hceil]
    exact (ceilDiv_le_iff_le_mul (show 0<a+b+c-2 by omega)).mp le_rfl
  rw [Nat.mul_assoc a b c,hr,show a+b+c-2=a+b-2+c by omega,
    Nat.mul_comm _ (a*m),Nat.mul_assoc a m] at h₀
  have h₁ := Nat.le_of_mul_le_mul_left h₀ (show 0<a by omega)
  rw [hb,Nat.add_mul,Nat.mul_add] at h₁
  rw [hb]
  omega

theorem transfer_budget (ha : 3≤a) (hr : r=a*m) (hb : b=m+k) (hc : c=m+m+e)
    (hkm : k≤m) (hbudget : k*c≤m*(a+b-2)) :
    k*e+(m+m+m)≤(m-k+1)*m+r := by
  let n := m-k+1
  have hn : k+n=m+1 := by unfold n; omega
  have ht : k*c + 2*m ≤ (a+b)*m := by
    rw [Nat.mul_comm m] at hbudget
    have hh := Nat.add_le_add_right hbudget (2*m)
    rwa [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2≤a+b)] at hh
  have heq : (a+b)*m + m = r + n*m + k*m + k*m := by
    have hh : (a+b).succ = a+n+k+k := by omega
    rw [hr,← Nat.succ_mul,hh,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  rw [hc,Nat.mul_add,Nat.mul_add] at ht
  unfold n at heq
  omega

#print axioms exact_budget
#print axioms transfer_budget
end RectangularH3.Packet.Star
