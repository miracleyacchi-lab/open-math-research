import MidSpareCritical

namespace RectangularH3.Packet.Multi.Spare

/-- The slice test is exactly the condition that the integer ceiling slack
can pay for the labels which do not fit in equal-sized owner blocks. -/
theorem slice_iff_remainder {a b c r : ℕ} (ha : 0<a) (hL : 2≤b+c)
    (hcrit : a*b*c≤(a+b+c-2)*r) :
    Slice a b c r ↔ r%a*L b c≤(a+b+c-2)*r-a*b*c := by
  have hD : a+b+c-2=a+L b c := by unfold L; omega
  have hparts : a*(r/a)+r%a=r := Nat.div_add_mod _ _
  have hsum :
      (a+b+c-2)*r = a*(r+(r/a)*L b c)+r%a*L b c := by
    rw [hD]
    calc
      (a+L b c)*r = a*r+r*L b c := by ring
      _ = a*r+(a*(r/a)+r%a)*L b c := by rw [hparts]
      _ = _ := by ring
  constructor
  · intro h
    have hh := Nat.mul_le_mul_left a h
    rw [← Nat.mul_assoc] at hh
    omega
  · intro h
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [← Nat.mul_assoc]
    omega

#print axioms slice_iff_remainder
end RectangularH3.Packet.Multi.Spare
