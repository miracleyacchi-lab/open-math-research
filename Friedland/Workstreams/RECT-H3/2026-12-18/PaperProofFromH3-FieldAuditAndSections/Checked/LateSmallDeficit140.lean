import Target
namespace RectangularH3
open scoped Nat
/-- For a ≥ 13, the small-deficit row is automatically past the four early gaps. -/
theorem late_of_smallDeficit_largeAxis140 {a b c : ℕ}
    (h : Strict a b c) (ha : 13 ≤ a) (hE : deficit a b c ≤ 3*b) :
    L a b+5≤c := by
  by_contra! hn
  have hab := h.ordered₁
  have hbc := h.ordered₂
  have hc : c≤2*L a b := by unfold L at *; omega
  have hc' : 3*c≤2*(L a b+c) := by omega
  let R := (a-4)*b
  have ht : 2*a≤3*(a-4) := by omega
  have hr : 2*(a*b)≤3*R := by
    simpa only [R,Nat.mul_assoc] using Nat.mul_le_mul_right b ht
  have hmul : 3*(a*b*c) ≤ 3*((L a b+c)*R) := calc
    _ = (a*b)*(3*c) := by ac_rfl
    _ ≤ (a*b)*(2*(L a b+c)) := by exact Nat.mul_le_mul_left _ hc'
    _ = (2*(a*b))*(L a b+c) := by ac_rfl
    _ ≤ (3*R)*(L a b+c) := Nat.mul_le_mul_right _ hr
    _ = _ := by ac_rfl
  have heq : a+b+c-2=L a b+c := by unfold L; omega
  have hp : 0<a+b+c-2 := by omega
  have hR : expected a b c≤R := by
    unfold expected
    apply (ceilDiv_le_iff_le_mul hp).2
    rw [heq]
    have hm : a*b*c≤(L a b+c)*R := by omega
    simpa only [Nat.mul_comm R] using hm
  have hb : 0<b := by omega
  have hprod : a*b=R + 4*b := by
    calc
      _ = ((a-4)+4)*b := by rw [Nat.sub_add_cancel (by omega : 4≤a)]
      _ = _ := Nat.add_mul _ _ _
  unfold deficit at hE
  omega
#print axioms late_of_smallDeficit_largeAxis140
end RectangularH3
