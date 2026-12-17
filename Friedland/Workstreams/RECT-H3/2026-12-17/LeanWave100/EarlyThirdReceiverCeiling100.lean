import EarlyPureNumericGrid102

namespace RectangularH3.EarlyTransport46

/-- The actual ceiling budget: no divisibility conditions on either margin. -/
theorem third_receiver_ceiling100 {m e q1 q2 : ℕ}
    (hm : 348 ≤ m) (he : 24 ≤ e) (hq : 2*(q1+2*q2) ≤ 5*m) :
    2*((q1+e-1)/e)+3*((q2+e-1)/e) ≤ m-1 := by
  have hd1 := Nat.div_mul_le_self (q1+e-1) e
  have hd2 := Nat.div_mul_le_self (q2+e-1) e
  have hL : (2*((q1+e-1)/e)+3*((q2+e-1)/e))*e ≤ 5*m+5*e := by
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 3]
    omega
  have heL : 5*m ≤ (m-6)*e := by
    calc
      5*m ≤ (m-6)*24 := by omega
      _ ≤ (m-6)*e := Nat.mul_le_mul_left _ he
  have hsum : (m-1)*e = (m-6)*e+5*e := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hright : 5*m+5*e ≤ (m-1)*e := by
    rw [hsum]
    exact Nat.add_le_add_right heL _
  exact Nat.le_of_mul_le_mul_right (hL.trans hright) (by omega : 0<e)

#print axioms third_receiver_ceiling100
end RectangularH3.EarlyTransport46
